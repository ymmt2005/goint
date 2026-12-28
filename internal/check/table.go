package check

import (
	"slices"
	"sort"
	"sync"
	"sync/atomic"
)

// A table has a set of rows, each with a tag, which is the level of the search that added it.
//
// New rows collect in a batch for each worker, so that they need not wait for each other. Now
// and then, flush sorts all of them, and compares them with the earlier ones in a single pass,
// which is much quicker than to look for one after another. So the table needs no index, and
// the earlier rows can be in tries, which take a few bytes for each.
type table struct {
	tools []*tool
	// reads has the variables in ascending order.
	reads []int
	// shape is that of the first keys of blocks, and of the keys that readers return. next is
	// the one to come: batches can have wider rows already.
	shape *shape
	next  atomic.Pointer[shape]
	mu    sync.Mutex

	// runs and fresh are the rows, without those in batches. fresh has those since the last call of take.
	runs, fresh []*run
	n           int

	batches []batch
	// waiting is about how many rows are in the batches. full says that they are more than most, so it is time for a flush.
	waiting atomic.Int64
	most    int64
	full    atomic.Bool
	// look is 0, or a number of rows after which the search ends. If a batch alone has more, add says so soon.
	look int
	// near has a scanner for each run, for a flush of a few rows. In a search with many small levels, they are often near those of the last
	// level, so these scanners have read their blocks already.
	near []*scanner
	// ordered is how many rows there were when the order of the columns was last decided.
	ordered int
}

// batch has the new rows of a worker. Whenever it is full, it gets rid of those that it has twice.
type batch struct {
	shape *shape
	keys  []uint64
	// n is how many rows there were after the last time, and full how many there have to be for the next time.
	n, full int
	// So another worker does not share the cache line.
	_ [16]uint64
}

// tool is what a goroutine needs to work on tables.
type tool struct {
	sorter sorter
	a, b   scanner
	keys   []uint64
}

// leastBatch is how many rows a batch can always have, and leastFlush how many all batches together can. Only tests change them.
var leastBatch, leastFlush = 1 << 6, 1 << 16

// nearBlocks is how many blocks of a run stay decoded for a flush of a few rows. With fewer, a search with many small levels decodes the same ones at each
// level, and takes several times as long.
const nearBlocks = 64

// mostReorder is how many rows a table has at most when it changes the order of its columns.
const mostReorder = 1 << 20

// newTable returns a table for some of the variables. Each of the tools is for a worker.
func newTable(tools []*tool, columns []int, vars int) *table {
	return tableOf(tools, columns, newShape(columns, make([]uint8, vars)))
}

// like returns an empty table for rows of this one.
func (t *table) like() *table {
	return tableOf(t.tools, t.reads, t.shape)
}

func tableOf(tools []*tool, columns []int, s *shape) *table {
	t := &table{tools: tools, reads: columns, shape: s, most: int64(leastFlush)}
	t.next.Store(s)
	t.batches = make([]batch, len(tools))
	for i := range t.batches {
		t.batches[i] = batch{shape: s, full: leastBatch}
	}
	return t
}

// add adds the columns of a row to the batch of a worker. It returns 0, or how many different rows this batch has, if it has just counted them.
func (t *table) add(worker int, row []uint32) int {
	b := &t.batches[worker]
	if !b.shape.fits(row) {
		s := t.wider(row)
		b.keys, b.shape = s.repack(b.shape, b.keys), s
	}
	k, at := b.shape.words, len(b.keys)
	if at+k > cap(b.keys) {
		b.keys = append(make([]uint64, 0, b.full*k), b.keys...)
	}
	b.keys = b.keys[:at+k]
	b.shape.pack(b.keys[at:], row)
	if at+k < b.full*k {
		return 0
	}
	n := b.sort()
	if t.waiting.Add(int64(n-b.n)) > t.most {
		t.full.Store(true)
	}
	b.n, b.full = n, max(leastBatch, 2*n)
	if t.look > 0 && n <= t.look {
		b.full = min(b.full, max(t.look+1, n+n/8))
	}
	return n
}

// sort sorts the rows, and returns how many are left without those that were there twice.
func (b *batch) sort() int {
	b.keys = sortKeys(b.keys, b.shape.words)
	return len(b.keys) / b.shape.words
}

// wider returns a shape that a row fits, and all rows so far.
func (t *table) wider(row []uint32) *shape {
	t.mu.Lock()
	defer t.mu.Unlock()
	s := t.next.Load()
	if !s.fits(row) {
		s = s.wider(row)
		t.next.Store(s)
	}
	return s
}

// flush moves the new rows out of the batches, with this tag. No other goroutine may use the table.
func (t *table) flush(tag uint32) {
	n := 0
	for i := range t.batches {
		b := &t.batches[i]
		n += len(b.keys) / b.shape.words
	}
	if n == 0 {
		return
	}
	if s := t.next.Load(); s != t.shape {
		for _, r := range slices.Concat(t.runs, t.fresh) {
			for _, p := range r.pieces {
				p.firsts, p.words = s.repack(t.shape, p.firsts), s.words
			}
		}
		t.shape = s
	}
	k := t.shape.words
	parts := max(1, min(n/4096, 4*len(t.tools)))
	parallel(len(t.batches), t.toolsFor(parts), func(_ *tool, i int) {
		if b := &t.batches[i]; len(b.keys) > 0 {
			if b.shape != t.shape {
				b.keys, b.shape = t.shape.repack(b.shape, b.keys), t.shape
			}
			if parts > 1 {
				b.sort()
			}
		}
	})
	// Some of the rows show where to cut all.
	var sample []uint64
	if parts > 1 {
		step := max(1, n/(64*parts)) * k
		for i := range t.batches {
			keys := t.batches[i].keys
			for at := 0; at < len(keys); at += step {
				sample = append(sample, keys[at:at+k]...)
			}
		}
		sample = sortKeys(sample, k)
		parts = min(parts, len(sample)/k)
	}
	pieces := make([]*sorted, parts)
	parallel(parts, t.toolsFor(parts), func(w *tool, p int) {
		cut := func(keys []uint64, p int) int {
			switch p {
			case 0:
				return 0
			case parts:
				return len(keys)
			}
			at := p * (len(sample) / k) / parts * k
			return firstNotLess(keys, sample[at:at+k])
		}
		w.keys = w.keys[:0]
		for i := range t.batches {
			keys := t.batches[i].keys
			w.keys = append(w.keys, keys[cut(keys, p):cut(keys, p+1)]...)
		}
		w.keys = sortKeys(w.keys, k)
		keys := w.keys
		for i, r := range slices.Concat(t.runs, t.fresh) {
			c := &w.a
			if parts == 1 {
				if i == len(t.near) {
					t.near = append(t.near, &scanner{readers: make([]reader, nearBlocks)})
				}
				c = t.near[i]
			}
			keys = c.without(t.shape, r, keys)
		}
		w.sorter.start(t.shape)
		for at := 0; at < len(keys); at += k {
			w.sorter.add(keys[at:at+k], tag)
		}
		pieces[p] = w.sorter.end()
	})
	if r := newRun(pieces); r.n > 0 {
		t.n += r.n
		t.fresh = t.merged(append(t.fresh, r))
	}
	// So the batches are not much larger than the tries, and there are not many passes over them.
	most := max(leastFlush, t.n/8)
	if t.look > 0 {
		// The batches can have twice as many as they say. Some of them may be known already, and it would take long to look for
		// each of the last ones.
		most = min(most, max(0, t.look-t.n)/2+t.look/256)
	}
	t.most = int64(most)
	for i := range t.batches {
		b := &t.batches[i]
		b.keys, b.n, b.full = b.keys[:0], 0, max(leastBatch, min(cap(b.keys)/k, most/len(t.batches)))
	}
	t.waiting.Store(0)
	t.full.Store(false)
}

// drain removes all rows, and returns them in order.
func (t *table) drain() []*run {
	t.flush(0)
	rows := t.fresh
	t.fresh, t.n, t.most, t.near = nil, 0, int64(leastFlush), nil
	return rows
}

// take returns the rows since the last call. They stay the same until the next one.
func (t *table) take() []*run {
	if t.n <= mostReorder && t.n >= 2*t.ordered {
		t.reorder()
		t.ordered = t.n
	}
	t.runs = t.merged(t.runs)
	return t.rest()
}

// rest is take for a search that ends here. The table stays as it is, so the rows that others have of it can still be read.
func (t *table) rest() []*run {
	if t.most > int64(leastFlush) {
		// Large batches would stay in memory until the next level, or for good.
		for i := range t.batches {
			t.batches[i].keys, t.batches[i].full = nil, leastBatch
		}
	}
	rows := t.fresh
	t.runs, t.fresh = append(t.runs, rows...), nil
	return rows
}

// reorder changes the order of the columns if another one is better.
func (t *table) reorder() {
	columns := t.shape.better()
	if slices.Equal(columns, t.shape.columns) {
		return
	}
	old, s := t.shape, newShape(columns, t.shape.widths)
	all := slices.Concat(t.runs, t.fresh)
	parallel(len(all), t.tools, func(w *tool, i int) {
		// The tag is in a last word behind each key.
		k := s.words + 1
		var keys []uint64
		row, key := make([]uint32, len(s.widths)), make([]uint64, k)
		for _, p := range all[i].pieces {
			w.each(old, p, func(from []uint64, tag uint32) {
				old.unpack(row, from)
				s.pack(key[:s.words], row)
				key[s.words] = uint64(tag)
				keys = append(keys, key...)
			})
		}
		keys = sortKeys(keys, k)
		w.sorter.start(s)
		for at := 0; at < len(keys); at += k {
			w.sorter.add(keys[at:at+k-1], uint32(keys[at+k-1]))
		}
		*all[i] = *newRun([]*sorted{w.sorter.end()})
	})
	t.putAway()
	t.shape, t.near = s, nil
	t.next.Store(s)
	for i := range t.batches {
		t.batches[i].shape = s
	}
}

// putAway lets the tools forget the runs that they worked on, so these do not stay in memory.
func (t *table) putAway() {
	for _, w := range t.tools {
		w.a.forget()
		w.b.forget()
	}
}

// toolsFor returns the tools for work that has so many parts of some size.
func (t *table) toolsFor(parts int) []*tool { return t.tools[:min(parts, len(t.tools))] }

// parallel calls f with each number below n.
func parallel(n int, tools []*tool, f func(w *tool, i int)) {
	if n == 0 {
		return
	}
	var next atomic.Int64
	work := func(w *tool) {
		for i := int(next.Add(1)) - 1; i < n; i = int(next.Add(1)) - 1 {
			f(w, i)
		}
	}
	var wg sync.WaitGroup
	for _, w := range tools[1:min(n, len(tools))] {
		wg.Go(func() { work(w) })
	}
	work(tools[0])
	wg.Wait()
}

// run has sorted rows.
type run struct {
	// Each piece has greater rows than the one before.
	pieces []*sorted
	n      int
}

func newRun(pieces []*sorted) *run {
	r := &run{}
	for _, p := range pieces {
		if p != nil {
			r.pieces = append(r.pieces, p)
			r.n += p.n
		}
	}
	return r
}

// merged returns the same rows in fewer runs: each of these has at least twice as many as the next one. So the number
// of runs grows only with the logarithm of that of the rows, and so does how often each row moves.
func (t *table) merged(runs []*run) []*run {
	var out []*run
	for _, r := range runs {
		out = append(out, r)
		for n := len(out); n > 1 && out[n-2].n < 2*out[n-1].n; n = len(out) {
			out[n-2] = t.merge(out[n-2], out[n-1])
			// Not only shorter: the run would stay in memory behind the end.
			out = slices.Delete(out, n-1, n)
		}
	}
	return out
}

func (t *table) merge(a, b *run) *run {
	if a.n < b.n {
		a, b = b, a
	}
	// Each part goes from the first key of a block to that of another one.
	const together = 64
	var cuts [][]uint64
	blocks := 0
	for _, p := range a.pieces {
		for i := range p.blocks() {
			if blocks%together == 0 {
				cuts = append(cuts, p.first(i))
			}
			blocks++
		}
	}
	pieces := make([]*sorted, len(cuts))
	parallel(len(cuts), t.toolsFor(len(cuts)), func(w *tool, i int) {
		var from, to []uint64
		if i > 0 {
			from = cuts[i]
		}
		if i+1 < len(cuts) {
			to = cuts[i+1]
		}
		x, y := &w.a, &w.b
		x.start(t.shape, a, from)
		y.start(t.shape, b, from)
		w.sorter.start(t.shape)
		for x.before(to) || y.before(to) {
			next := x
			if !x.before(to) || y.before(to) && compareKeys(y.key(), x.key()) < 0 {
				next = y
			}
			w.sorter.add(next.key(), next.tags[next.at])
			next.advance()
		}
		pieces[i] = w.sorter.end()
	})
	// The two runs are out of use now.
	t.putAway()
	for _, c := range t.near {
		if c.run == a || c.run == b {
			c.forget()
		}
	}
	return newRun(pieces)
}

// scanner goes through the keys of a run.
type scanner struct {
	// readers share the blocks. The zero value gets a single one.
	readers      []reader
	shape        *shape
	run          *run
	piece, block int
	keys         []uint64
	tags         []uint32
	at           int
	done         bool
}

// start goes to the first key that is not less than from, which can be nil.
func (c *scanner) start(s *shape, r *run, from []uint64) {
	c.shape, c.run, c.done = s, r, false
	c.piece, c.block = 0, 0
	if from != nil {
		c.piece = max(0, sort.Search(len(r.pieces), func(i int) bool { return compareKeys(r.pieces[i].first(0), from) > 0 })-1)
		p := r.pieces[c.piece]
		c.block = max(0, sort.Search(p.blocks(), func(i int) bool { return compareKeys(p.first(i), from) > 0 })-1)
	}
	c.load()
	if from == nil {
		return
	}
	c.at = firstNotLess(c.keys, from) / s.words
	if c.at == len(c.tags) {
		// It is the first one of the next block, if there is one.
		c.at--
		c.advance()
	}
}

func (c *scanner) load() {
	c.keys, c.tags = c.read(c.shape, c.run.pieces[c.piece], c.block)
	c.at = 0
}

func (c *scanner) read(s *shape, from *sorted, block int) (keys []uint64, tags []uint32) {
	if c.readers == nil {
		c.readers = make([]reader, 1)
	}
	return c.readers[block%len(c.readers)].read(s, from, block)
}

func (c *scanner) key() []uint64 { return c.keys[c.at*c.shape.words : (c.at+1)*c.shape.words] }

func (c *scanner) advance() {
	if c.at++; c.at < len(c.tags) {
		return
	}
	if c.block++; c.block == c.run.pieces[c.piece].blocks() {
		c.piece, c.block = c.piece+1, 0
		if c.piece == len(c.run.pieces) {
			c.done = true
			return
		}
	}
	c.load()
}

// before reports whether there is a key that is less than to. If to is nil, any key is.
func (c *scanner) before(to []uint64) bool {
	return !c.done && (to == nil || compareKeys(c.key(), to) < 0)
}

// has reports whether one of some runs has a key.
func (c *scanner) has(s *shape, runs []*run, key []uint64) bool {
	_, ok := c.tag(s, runs, key)
	return ok
}

// tag returns the tag of a key, if one of some runs has it.
func (c *scanner) tag(s *shape, runs []*run, key []uint64) (tag uint32, ok bool) {
	for _, r := range runs {
		if c.start(s, r, key); !c.done && compareKeys(c.key(), key) == 0 {
			return c.tags[c.at], true
		}
	}
	return 0, false
}

// forget lets go of the run, so it does not stay in memory. The buffers stay.
func (c *scanner) forget() {
	c.run, c.done = nil, true
	for i := range c.readers {
		c.readers[i].from, c.readers[i].data = nil, nil
	}
}

// without removes from sorted keys those that a run has.
func (c *scanner) without(s *shape, r *run, keys []uint64) []uint64 {
	if len(keys) == 0 {
		return keys
	}
	k := s.words
	c.start(s, r, keys[:k])
	kept := keys[:0]
	for at := 0; at < len(keys); at += k {
		key := keys[at : at+k]
		if !c.done && compareKeys(c.keys[len(c.keys)-k:], key) < 0 {
			// Many blocks may be between them.
			c.start(s, r, key)
		}
		for !c.done && compareKeys(c.key(), key) < 0 {
			c.advance()
		}
		if c.done || compareKeys(c.key(), key) != 0 {
			kept = append(kept, key...)
		}
	}
	return kept
}

// levels returns the rows with the tags from from to to, each tag for itself. The pieces are in the order of their first rows.
func (t *table) levels(from, to uint32) [][]*sorted {
	var pieces []*sorted
	for _, r := range slices.Concat(t.runs, t.fresh) {
		pieces = append(pieces, r.pieces...)
	}
	n := int(to - from + 1)
	out := make([][]*sorted, n)
	var mu sync.Mutex
	parallel(len(pieces), t.toolsFor(len(pieces)), func(w *tool, i int) {
		sorters := make([]*sorter, n)
		w.each(t.shape, pieces[i], func(key []uint64, tag uint32) {
			if tag < from || tag > to {
				return
			}
			s := sorters[tag-from]
			if s == nil {
				s = &sorter{}
				s.start(t.shape)
				sorters[tag-from] = s
			}
			s.add(key, tag)
		})
		for l, s := range sorters {
			if s != nil {
				p := s.end()
				mu.Lock()
				out[l] = append(out[l], p)
				mu.Unlock()
			}
		}
	})
	for _, level := range out {
		slices.SortFunc(level, func(a, b *sorted) int { return compareKeys(a.first(0), b.first(0)) })
	}
	return out
}

// each calls f with each key of a piece, in a shape, and its tag.
func (w *tool) each(s *shape, p *sorted, f func(key []uint64, tag uint32)) {
	for b := range p.blocks() {
		keys, tags := w.a.read(s, p, b)
		for i, tag := range tags {
			f(keys[i*s.words:(i+1)*s.words], tag)
		}
	}
}

// keysOf calls f with each key of some runs with the shape of the table, and its tag, one run after another.
func (t *table) keysOf(rows []*run, f func(key []uint64, tag uint32)) {
	for _, r := range rows {
		for _, p := range r.pieces {
			t.tools[0].each(t.shape, p, f)
		}
	}
}

// sortedKeys returns all keys of some runs in order, for hasKey.
func (t *table) sortedKeys(rows []*run) (keys []uint64) {
	t.keysOf(rows, func(key []uint64, _ uint32) { keys = append(keys, key...) })
	if len(rows) > 1 {
		keys = sortKeys(keys, t.shape.words)
	}
	return keys
}

// hasKey reports whether a key is one of some sorted ones.
func hasKey(keys, key []uint64) bool {
	at := firstNotLess(keys, key)
	return at < len(keys) && compareKeys(keys[at:at+len(key)], key) == 0
}
