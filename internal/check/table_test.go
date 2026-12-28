package check

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"math/bits"
	"math/rand/v2"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
	"weak"

	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

func toolsOf(n int) (tools []*tool) {
	for range n {
		tools = append(tools, &tool{})
	}
	return tools
}

// randomShape returns a shape of some of the variables, with every width from 0 to 32 sooner or later.
func randomShape(r *rand.Rand, vars int) *shape {
	widths := make([]uint8, vars)
	for i := range widths {
		switch r.IntN(4) {
		case 0:
			widths[i] = uint8(r.IntN(33))
		case 1:
			widths[i] = 32
		default:
			widths[i] = uint8(r.IntN(6))
		}
	}
	return newShape(r.Perm(vars)[:r.IntN(vars+1)], widths)
}

// randomRow sets the columns of a row. If few is true, there are few different numbers for each.
func randomRow(r *rand.Rand, s *shape, row []uint32, few bool) {
	for _, v := range s.columns {
		n := uint32(r.Uint64() & (1<<s.widths[v] - 1))
		if few {
			n = uint32(1<<s.widths[v]-1) - n%3*uint32(min(1, s.widths[v]))
		}
		row[v] = n & uint32(1<<s.widths[v]-1)
	}
}

// compareRows compares the columns in their order.
func compareRows(s *shape, a, b []uint32) int {
	for _, v := range s.columns {
		if a[v] != b[v] {
			if a[v] < b[v] {
				return -1
			}
			return 1
		}
	}
	return 0
}

// TestShape checks that keys have all of a row, in every shape, and are in the same order as the rows.
func TestShape(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	var seen [33]bool
	for range 3000 {
		const vars = 9
		s := randomShape(r, vars)
		used := 0
		for _, v := range s.columns {
			seen[s.widths[v]] = true
			used += int(s.widths[v])
		}
		if s.words < 1 || s.words*64 < used || s.words > 1+used/33 {
			t.Fatalf("%d bits in %d words", used, s.words)
		}
		rows, keys := [2][]uint32{}, [2][]uint64{}
		for i := range rows {
			rows[i], keys[i] = make([]uint32, vars), make([]uint64, s.words)
			randomRow(r, s, rows[i], i == 1)
			if r.IntN(3) == 0 && i == 1 {
				rows[1] = slices.Clone(rows[0])
			}
			// What was there before does not matter.
			keys[i][0] = r.Uint64()
			if !s.fits(rows[i]) {
				t.Fatalf("%v does not fit in %v", rows[i], s.widths)
			}
			s.pack(keys[i], rows[i])
			back := slices.Clone(rows[i])
			for _, v := range s.columns {
				back[v] = ^uint32(0)
			}
			if s.unpack(back, keys[i]); !slices.Equal(back, rows[i]) {
				t.Fatalf("%v became %v", rows[i], back)
			}
		}
		if got, want := compareKeys(keys[0], keys[1]), compareRows(s, rows[0], rows[1]); got != want {
			t.Fatalf("%v and %v: got %d, want %d", rows[0], rows[1], got, want)
		}

		row := slices.Clone(rows[0])
		for _, v := range s.columns {
			if r.IntN(2) == 0 {
				row[v] = uint32(r.Uint64() >> (32 + r.IntN(33)))
			}
		}
		wide := s.wider(row)
		if !wide.fits(row) || !slices.Equal(wide.columns, s.columns) {
			t.Fatalf("%v does not fit in %v", row, wide.widths)
		}
		for _, v := range s.columns {
			if want := max(s.widths[v], uint8(bits.Len32(row[v]))); wide.widths[v] != want {
				t.Fatalf("the width is %d, want %d", wide.widths[v], want)
			}
			if row[v] = 0; wide.widths[v] < 32 {
				if row[v] = 1 << wide.widths[v]; wide.fits(row) {
					t.Fatalf("%v fits in %v", row, wide.widths)
				}
				row[v] = 0
			}
		}
		both := wide.repack(s, slices.Concat(keys[0], keys[1]))
		for i := range rows {
			got := slices.Clone(rows[i])
			if wide.unpack(got, both[i*wide.words:(i+1)*wide.words]); !slices.Equal(got, rows[i]) {
				t.Fatalf("%v became %v in a wider shape", rows[i], got)
			}
		}
	}
	if i := slices.Index(seen[:], false); i >= 0 {
		t.Errorf("nothing had the width %d", i)
	}
}

// TestSortKeys compares with sorting texts, for few and many keys, and with many of them the same.
func TestSortKeys(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	for range 2000 {
		words, n := 1+r.IntN(4), r.IntN(300)
		values := uint64(1 + r.IntN(20))
		var keys []uint64
		var want []string
		for range n {
			var text []byte
			for range words {
				x := r.Uint64N(values) << r.IntN(61)
				keys, text = append(keys, x), binary.BigEndian.AppendUint64(text, x)
			}
			want = append(want, string(text))
		}
		if r.IntN(4) == 0 {
			// They can be in order already.
			keys = sortKeys(keys, words)
		}
		slices.Sort(want)
		want = slices.Compact(want)
		keys = sortKeys(keys, words)
		if len(keys) != len(want)*words {
			t.Fatalf("%d keys, want %d", len(keys)/words, len(want))
		}
		for i := range want {
			var text []byte
			for _, x := range keys[i*words : (i+1)*words] {
				text = binary.BigEndian.AppendUint64(text, x)
			}
			if string(text) != want[i] {
				t.Fatalf("the key %d of %d is wrong", i, len(want))
			}
			key := keys[i*words : (i+1)*words]
			if at := firstNotLess(keys, key); at != i*words || !hasKey(keys, key) {
				t.Fatalf("the key %d is at %d", i, at/words)
			}
			if after := append(slices.Clone(key[:words-1]), key[words-1]+1); hasKey(keys, after) != (i+1 < len(want) && slices.Equal(after, keys[(i+1)*words:(i+2)*words])) {
				t.Fatalf("a key after %d", i)
			}
		}
	}
}

// TestBlocks writes and reads keys of all shapes, with sizes around those of blocks.
func TestBlocks(t *testing.T) {
	r := rand.New(rand.NewPCG(5, 6))
	var w sorter
	var read reader
	for round := range 1500 {
		const vars = 7
		s := randomShape(r, vars)
		n := 1 + r.IntN(20)
		if round%4 == 0 {
			n = blockRows*(1+r.IntN(2)) + r.IntN(3) - 1
		}
		var keys []uint64
		row, key := make([]uint32, vars), make([]uint64, s.words)
		few := r.IntN(2) == 0
		for range n {
			randomRow(r, s, row, few && r.IntN(8) > 0)
			s.pack(key, row)
			keys = append(keys, key...)
		}
		keys = sortKeys(keys, s.words)
		n = len(keys) / s.words
		tags := make([]uint32, n)
		least, spread := r.Uint32()>>r.IntN(33), uint32(1)<<r.IntN(8)
		for i := range tags {
			tags[i] = least + min(r.Uint32N(spread), ^least)
		}
		w.start(s)
		for i, tag := range tags {
			w.add(keys[i*s.words:(i+1)*s.words], tag)
		}
		out := w.end()
		if out.n != n || out.blocks() != (n+blockRows-1)/blockRows {
			t.Fatalf("%d keys in %d blocks, want %d", out.n, out.blocks(), n)
		}
		// Another shape with more bits must give the same rows.
		wide := s.wider(row)
		for _, v := range s.columns {
			row[v] = uint32(r.Uint64() >> (32 + r.IntN(33)))
		}
		wide = wide.wider(row)
		for _, as := range []*shape{s, wide} {
			for _, b := range r.Perm(out.blocks()) {
				gotKeys, gotTags := read.read(as, out, b)
				from, to := b*blockRows, min(n, (b+1)*blockRows)
				want := keys[from*s.words : to*s.words]
				if as == wide {
					want = wide.repack(s, want)
				} else if !slices.Equal(out.first(b), want[:s.words]) {
					t.Fatalf("the first key of block %d is wrong", b)
				}
				if !slices.Equal(gotKeys, want) || !slices.Equal(gotTags, tags[from:to]) {
					t.Fatalf("block %d of %d keys with the widths %v in the order %v is wrong", b, n, s.widths, s.columns)
				}
			}
		}
	}
	w.start(newShape(nil, nil))
	if w.end() != nil {
		t.Error("there is something without keys")
	}
}

// checkRuns checks the order in runs and their sizes, and returns all rows with their tags.
func checkRuns(t *testing.T, tb *table, runs []*run) map[string]uint32 {
	t.Helper()
	out := map[string]uint32{}
	row := make([]uint32, len(tb.shape.widths))
	var read reader
	for _, r := range runs {
		var last []uint64
		n := 0
		for _, p := range r.pieces {
			for b := range p.blocks() {
				keys, tags := read.read(tb.shape, p, b)
				if !slices.Equal(p.first(b), keys[:tb.shape.words]) {
					t.Fatal("the first key of a block is wrong")
				}
				for i, tag := range tags {
					key := keys[i*tb.shape.words : (i+1)*tb.shape.words]
					if last != nil && compareKeys(last, key) >= 0 {
						t.Fatal("the keys are not in order")
					}
					last = slices.Clone(key)
					clear(row)
					tb.shape.unpack(row, key)
					if r.filter.lacks(tb.shape, key) {
						t.Fatalf("the filter of a run does not know its row %v", row)
					}
					if _, ok := out[fmt.Sprint(row)]; ok {
						t.Fatalf("%v is there twice", row)
					}
					out[fmt.Sprint(row)] = tag
					n++
				}
			}
		}
		if n != r.n || n == 0 {
			t.Fatalf("a run has %d rows, but says %d", n, r.n)
		}
	}
	return out
}

// TestMerged checks that there are few runs, also after some came at once. Each flush goes through all of them.
func TestMerged(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 1))
	tb := newTable(toolsOf(1), []int{0}, 1)
	// The runs need the same shape, so the largest number comes first.
	tb.add(0, []uint32{1 << 12})
	tb.drain()
	for _, sizes := range [][]int{{}, {5}, {100, 10, 100, 10}, {10, 100, 10, 100}, {1, 1, 1, 1, 1}, {64, 16, 4, 1, 64, 16, 4, 1, 64, 16, 4, 1}, {r.IntN(99) + 1, r.IntN(99) + 1, r.IntN(99) + 1, r.IntN(99) + 1}} {
		var runs []*run
		next := uint32(0)
		for _, n := range sizes {
			for range n {
				tb.add(0, []uint32{next})
				next++
			}
			runs = append(runs, tb.drain()...)
		}
		runs = tb.merged(runs)
		for i, r := range runs {
			if i > 0 && runs[i-1].n < 2*r.n {
				t.Errorf("%v: a run of %d is before one of %d", sizes, runs[i-1].n, r.n)
			}
		}
		if n := len(checkRuns(t, tb, runs)); n != int(next) {
			t.Errorf("%v: there are %d rows, want %d", sizes, n, next)
		}
	}
}

// TestManyColumns has rows that differ only behind the first 65,536 columns.
func TestManyColumns(t *testing.T) {
	const vars = 1<<16 + 1
	columns := make([]int, vars)
	for i := range columns {
		columns[i] = i
	}
	tb := newTable(toolsOf(1), columns, vars)
	for last := range uint32(2) {
		row := make([]uint32, vars)
		row[vars-1] = last
		tb.add(0, row)
	}
	tb.flush(0)
	if n := len(checkRuns(t, tb, tb.take())); n != 2 {
		t.Errorf("there are %d rows, want 2", n)
	}
}

// TestForgetsRuns checks that a table does not keep runs in memory that it has merged into others, however large the levels are.
func TestForgetsRuns(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 1))
	tb := newTable(toolsOf(3), []int{0, 1}, 2)
	old := map[weak.Pointer[sorted]]bool{}
	next, reordered := uint32(0), false
	for level := range uint32(60) {
		// A search flushes several times at a large level.
		flushes := 1 + r.IntN(3)
		if level == 0 {
			flushes += 2
		}
		for i := range flushes {
			// Small flushes use only the first tool, and large ones all.
			n := 1 + r.IntN(1<<r.IntN(16))
			if level == 0 {
				// The columns get another order after this level, when small flushes have read the runs.
				n = 1000 >> (3 * i)
			}
			for range n {
				tb.add(r.IntN(3), []uint32{next, next % 7})
				next++
			}
			tb.flush(level)
			for _, r := range slices.Concat(tb.runs, tb.fresh) {
				for _, p := range r.pieces {
					old[weak.Make(p)] = true
				}
			}
		}
		columns := tb.shape.columns
		tb.take()
		reordered = reordered || !slices.Equal(columns, tb.shape.columns)
		live := map[*sorted]bool{}
		for _, r := range tb.runs {
			for _, p := range r.pieces {
				live[p] = true
			}
		}
		runtime.GC()
		for w := range old {
			if p := w.Value(); p == nil {
				delete(old, w)
			} else if !live[p] {
				t.Fatalf("level %d: a piece with %d of the %d rows is still in memory", level, p.n, tb.n)
			}
		}
	}
	runtime.KeepAlive(tb)
	if !reordered {
		t.Error("the columns stayed in the same order")
	}
}

// TestFilter checks that a filter knows each row of its run, also after runs were merged or got another shape, and hardly any other key. Some keys have one
// word, and some two or more.
func TestFilter(t *testing.T) {
	for _, large := range []int{0, 2, 5} {
		r := rand.New(rand.NewPCG(2, 2))
		vars := 3 + large
		columns := make([]int, vars)
		for c := range columns {
			columns[c] = c
		}
		tb := newTable(toolsOf(3), columns, vars)
		random := func(level uint32) []uint32 {
			row := []uint32{r.Uint32N(5 + level*level), r.Uint32N(40), level / 3}
			for range large {
				row = append(row, r.Uint32N(4)<<29)
			}
			return row
		}
		made, other, wrong := 0, 0, 0
		for level := range uint32(100) {
			// The columns get wider with the levels. This row has the largest numbers so far.
			most := []uint32{4 + level*level, 39, level / 3}
			for range large {
				most = append(most, 3<<29)
			}
			tb.add(0, most)
			for range r.IntN(60) {
				tb.add(r.IntN(3), random(level))
			}
			for _, u := range tb.runs {
				// As if it was read very often.
				u.decoded.Store(1000)
			}
			tb.flush(level)
			tb.take()
			// It checks the filters that the table has made.
			rows := checkRuns(t, tb, tb.runs)
			for _, u := range tb.runs {
				if u.filter == nil {
					continue
				}
				made++
				key := make([]uint64, tb.shape.words)
				if (&filter{new(shape), make([]uint64, 1)}).lacks(tb.shape, key) {
					t.Fatal("a filter for another shape says something")
				}
				for i := range 20 {
					// Only one column is different from a row of the run, so at most one word of the key is.
					row := make([]uint32, vars)
					tb.shape.unpack(row, u.pieces[0].first(0))
					row[i%vars] = random(level)[i%vars]
					if _, ok := rows[fmt.Sprint(row)]; ok {
						continue
					}
					tb.shape.pack(key, row)
					if other++; !u.filter.lacks(tb.shape, key) {
						wrong++
					}
				}
			}
		}
		if words := tb.shape.words; made < 100 || other < 500 || wrong > other/10 || (words > 1) != (large > 0) {
			t.Errorf("%d words: %d filters were wrong for %d of %d keys", words, made, wrong, other)
		}
	}
}

// TestLargeFilter checks the filter of a run that has many pieces, from one flush or from a merge.
func TestLargeFilter(t *testing.T) {
	// This is the best order of the columns already. Another order would make one piece of each run.
	tb := newTable(toolsOf(3), []int{1, 0}, 2)
	// All numbers have the same width, so the filters stay.
	next := uint32(7 << 14)
	add := func(level uint32, n int) {
		for range n {
			tb.add(int(next%3), []uint32{next / 7, next % 7})
			next++
		}
		tb.flush(level)
		tb.take()
	}
	add(0, 40000)
	for level, n := range []int{100, 30000, 100} {
		large := tb.runs[0]
		large.decoded.Store(1 << 20)
		add(uint32(level+1), n)
		if len(large.pieces) < 3 || large.filter == nil {
			t.Fatalf("a run of %d pieces has no filter", len(large.pieces))
		}
		if tb.runs[0] == large {
			checkRuns(t, tb, tb.runs)
		}
	}
	if n := tb.runs[0].n; n < 70000 {
		t.Errorf("the large run has %d rows, so there was no merge", n)
	}
}

// TestOldFilter checks that a run loses its filter when a column gets wider, and gets another one only after it was read often again.
func TestOldFilter(t *testing.T) {
	tb := newTable(toolsOf(1), []int{0}, 1)
	level := uint32(0)
	add := func(n uint32) {
		tb.add(0, []uint32{n})
		tb.flush(level)
		tb.take()
		level++
	}
	for n := range uint32(1000) {
		tb.add(0, []uint32{2 * n})
	}
	add(2001)
	// Each of these reads one of the four blocks of the first run.
	for i, wide := range []uint32{5000, 50000} {
		reads := 0
		for ; tb.runs[0].filter == nil && reads < 1000; reads++ {
			add(uint32(2*reads + 1 + 500*i))
		}
		if reads < 5 || reads > 30 {
			t.Errorf("round %d: the run has a filter after %d reads", i, reads)
		}
		add(wide)
		if tb.runs[0].n != 1001 || tb.runs[0].filter != nil {
			t.Errorf("round %d: a run of %d rows still has its old filter", i, tb.runs[0].n)
		}
	}
}

// TestManyLevels checks that a search with many small levels does not read a large part of its states again at each of them, and that filters are made only
// where they save more than they cost. The limits are between what the search needs and what it needs without filters, or with too many of them.
func TestManyLevels(t *testing.T) {
	// Variables that get wider at different levels, one after another.
	const vars = 30
	var names, zero, grow strings.Builder
	for i := range vars {
		fmt.Fprintf(&names, "var v%d: int ", i)
		fmt.Fprintf(&zero, ", v%d' = 0", i)
		fmt.Fprintf(&grow, ", v%d' = if (x %% %d == %d) v%d + 1 else v%d", i, vars, i, i, i)
	}
	const start = "action init = all { x' = 0, y' = 0 } "
	for _, c := range []struct {
		name, src    string
		levels, most int
	}{
		{"a clock", start + "action step = all { x < 4000, x' = x + 1, nondet i = 0.to(39).oneOf() y' = i }", 4001, 140000},
		{"two counters", start + "action step = any { all { x < 400, x' = x + 1, y' = y }, all { y < 400, y' = y + 1, x' = x } }", 801, 50000},
		{"no new values", start + "action step = all { val n = ((x * 128 + y) * 5 + 3) % 16384 all { x' = n / 128, y' = n % 128 } }", 16384, 130000},
		{"a clock with large levels", start + "action step = all { x < 300, x' = x + 1, nondet i = 0.to(1999).oneOf() y' = i }", 301, 32000},
		{"many variables", names.String() + "action init = all { x' = 0, y' = 0" + zero.String() + " } action step = all { x < 3000, x' = x + 1, nondet i = 0.to(9).oneOf() y' = i" +
			grow.String() + " }", 3001, 70000},
	} {
		p, err := program(t, "module main { var x: int var y: int "+c.src+" val fine = x >= 0 }", "fine")
		if err != nil {
			t.Fatal(err)
		}
		s, r, err := runSearch(t.Context(), p, Options{Invariants: []int{2}, Workers: 1}, nil)
		if err != nil {
			t.Fatal(err)
		}
		decoded := 0
		for _, w := range s.workers {
			decoded += w.a.in.decoded + w.b.in.decoded
		}
		if r.Depth+1 != c.levels || decoded > c.most {
			t.Errorf("%s: read %d blocks for %d levels, want at most %d for %d", c.name, decoded, r.Depth+1, c.most, c.levels)
		}
	}
}

// tiny makes tables flush all the time for a test.
func tiny(t *testing.T) {
	b, f, l := leastBatch, leastFlush, levelsAtOnce
	leastBatch, leastFlush, levelsAtOnce = 1, 1, 2
	t.Cleanup(func() { leastBatch, leastFlush, levelsAtOnce = b, f, l })
}

// TestTable adds random rows on several workers, and compares the table with a map after each level. The numbers grow, so the
// shape changes in between, and with it the order of the columns.
func TestTable(t *testing.T) {
	for _, small := range []bool{false, true} {
		t.Run(fmt.Sprint(small), func(t *testing.T) {
			if small {
				tiny(t)
			}
			reordered := 0
			for seed := range uint64(40) {
				r := rand.New(rand.NewPCG(seed, 7))
				const vars = 6
				reads := r.Perm(vars)[:1+r.IntN(vars)]
				slices.Sort(reads)
				workers := 1 + r.IntN(4)
				tb := newTable(toolsOf(workers), reads, vars)
				want := map[string]uint32{}
				grows := make([]int, vars)
				for i := range grows {
					grows[i] = r.IntN(4)
				}
				for level := range uint32(12) {
					perWorker := 1 + r.IntN(1<<r.IntN(11))
					fresh := map[string]uint32{}
					rows := make([][][]uint32, workers)
					for w := range rows {
						for range perWorker {
							row := make([]uint32, vars)
							for _, v := range reads {
								row[v] = r.Uint32N(1 + uint32(grows[v])*(level+1)*(level+1))
							}
							rows[w] = append(rows[w], row)
							if _, ok := want[fmt.Sprint(row)]; !ok {
								fresh[fmt.Sprint(row)] = level
							}
						}
					}
					columns := tb.shape.columns
					// Several goroutines add rows until the table is full. Then a flush makes room.
					next := make([]int, workers)
					for done := false; !done; tb.flush(level) {
						var wg sync.WaitGroup
						for w := range workers {
							wg.Go(func() {
								for next[w] < len(rows[w]) && !tb.full.Load() {
									tb.add(w, rows[w][next[w]])
									next[w]++
								}
							})
						}
						wg.Wait()
						done = true
						for w := range workers {
							done = done && next[w] == len(rows[w])
						}
					}
					if got := checkRuns(t, tb, tb.fresh); !equalRows(got, fresh) {
						t.Fatalf("seed %d, level %d: %d new rows, want %d", seed, level, len(got), len(fresh))
					}
					if got := checkRuns(t, tb, tb.take()); !equalRows(got, fresh) {
						t.Fatalf("seed %d, level %d: take returns %d rows, want %d", seed, level, len(got), len(fresh))
					}
					for row, tag := range fresh {
						want[row] = tag
					}
					if got := checkRuns(t, tb, tb.runs); !equalRows(got, want) || tb.n != len(want) || tb.waiting.Load() != 0 {
						t.Fatalf("seed %d, level %d: the table has %d rows and says %d, want %d", seed, level, len(got), tb.n, len(want))
					}
					if !slices.Equal(columns, tb.shape.columns) {
						reordered++
					}
				}
				from := uint32(r.IntN(12))
				to := from + uint32(r.IntN(12-int(from)))
				levels := tb.levels(from, to)
				total := 0
				for i, pieces := range levels {
					for _, p := range pieces {
						for row, tag := range checkRuns(t, tb, []*run{newRun([]*sorted{p})}) {
							if want[row] != tag || tag != from+uint32(i) {
								t.Fatalf("%s has the level %d, want %d", row, tag, want[row])
							}
							total++
						}
					}
				}
				for _, tag := range want {
					if from <= tag && tag <= to {
						total--
					}
				}
				if total != 0 || len(levels) != int(to-from+1) {
					t.Fatalf("%d rows too many", total)
				}
			}
			if reordered == 0 {
				t.Error("no table changed the order of its columns")
			}
		})
	}
}

func equalRows(a, b map[string]uint32) bool {
	if len(a) != len(b) {
		return false
	}
	for row, tag := range a {
		if other, ok := b[row]; !ok || other != tag {
			return false
		}
	}
	return true
}

// TestLargeTable flushes and merges so many rows that all workers take part, of one and of several words.
func TestLargeTable(t *testing.T) {
	for _, vars := range []int{2, 6} {
		const workers = 4
		tb := newTable(toolsOf(workers), []int{0, 1, 2, 3, 4, 5}[:vars], vars)
		row := func(i uint32, row []uint32) []uint32 {
			for v := range row {
				row[v] = i * 0x9e3779b1 >> (3 * v)
			}
			row[0] = i
			return row
		}
		n := uint32(0)
		for level, more := range []uint32{5, 40000, 90000, 60000, 200} {
			var wg sync.WaitGroup
			for w := range uint32(workers) {
				wg.Go(func() {
					r := make([]uint32, vars)
					// Two workers add each of the new ones, and some old ones.
					for i := n / 2; i < n+more; i++ {
						if i%workers == w || (i+1)%workers == w {
							tb.add(int(w), row(i, r))
						}
					}
				})
			}
			wg.Wait()
			tb.flush(uint32(level))
			if got := checkRuns(t, tb, tb.take()); len(got) != int(more) {
				t.Fatalf("%d variables, level %d: %d rows are new, want %d", vars, level, len(got), more)
			}
			n += more
		}
		if got := checkRuns(t, tb, tb.runs); len(got) != int(n) || len(tb.runs) > 3 {
			t.Errorf("%d rows in %d runs, want %d", len(got), len(tb.runs), n)
		}
	}
}

// TestFull checks that a table asks for a flush in time, also after the first one, and that rows which are there twice do not count.
func TestFull(t *testing.T) {
	b, f := leastBatch, leastFlush
	defer func() { leastBatch, leastFlush = b, f }()
	leastBatch, leastFlush = 4, 20
	const workers = 2
	tb := newTable(toolsOf(workers), []int{0}, 1)
	n := uint32(0)
	for round := range 4 {
		most := int(tb.most)
		for range 1000 {
			tb.add(0, []uint32{n + 1})
		}
		if tb.full.Load() {
			t.Fatal("the same row fills the table")
		}
		added := 0
		for ; !tb.full.Load(); added++ {
			n++
			tb.add(added%workers, []uint32{n})
		}
		if added <= most-workers || added > 2*most+2*workers*leastBatch {
			t.Errorf("round %d: the table is full after %d rows, want %d or some more", round, added, most)
		}
		tb.flush(0)
	}
}

// TestSortedKeys checks that the rows of several runs come in one order.
func TestSortedKeys(t *testing.T) {
	tb := newTable(toolsOf(1), []int{0}, 1)
	for _, rows := range [][2]uint32{{100, 200}, {0, 10}, {250, 252}} {
		for i := rows[0]; i < rows[1]; i++ {
			tb.add(0, []uint32{i})
		}
		tb.flush(0)
	}
	if len(tb.fresh) != 3 {
		t.Fatalf("there are %d runs", len(tb.fresh))
	}
	for n := range 4 {
		if keys := tb.sortedKeys(tb.fresh[:n]); !slices.IsSorted(keys) || len(keys) != []int{0, 100, 110, 112}[n] {
			t.Errorf("%d runs: got %v", n, keys)
		}
	}
}

// TestTraceAtLimit checks traces if the search ended in the middle of a level: running its steps again leads to states and values
// that it does not know.
func TestTraceAtLimit(t *testing.T) {
	p, err := program(t, `module main { var a: int
  var b: int
  var c: int
  action init = all { a' = 0, b' = 0, c' = 0 }
  action step = { nondet i = 1.to(300).oneOf() all { a < 2, a' = a + 1, b' = i, c' = if (i % 7 == 3) b else 0 } }
  val low = c < 3 }`, "low")
	if err != nil {
		t.Fatal(err)
	}
	violations := 0
	for limit := range 40 {
		r, err := Run(t.Context(), p, Options{Invariants: []int{2}, MaxStates: 300 + 40*limit, Workers: 1 + limit%4})
		if err != nil {
			t.Fatal(err)
		}
		tr := r.Violated[2]
		if tr == nil {
			continue
		}
		violations++
		if len(tr.States) != 3 || len(tr.Steps) != 3 {
			t.Fatalf("limit %d: the trace is %v", limit, tr.States)
		}
		first, second := tr.States[1], tr.States[2]
		if text(first[:1]) != "[1]" || text(second[:1]) != "[2]" || !value.Equal(second[2], first[1]) || value.CompareInt(second[2], value.Int(3)) < 0 {
			t.Fatalf("limit %d: the trace is %v", limit, tr.States)
		}
	}
	if violations == 0 {
		t.Error("no search found a violation")
	}
}

// TestTraceAfterReorder checks the trace to a state that the search found before it changed the order of the columns.
func TestTraceAfterReorder(t *testing.T) {
	p, err := program(t, `module main { var a: int
  var b: int
  action init = all { a' = 0, b' = 0 }
  action step = any { all { b < 5, b' = b + 1, a' = 0 }, all { b == 5, a < 300, a' = a + 1, b' = 5 } }
  val seen = b == 4 }`, "seen")
	if err != nil {
		t.Fatal(err)
	}
	s, r, err := runSearch(t.Context(), p, Options{Observations: []int{2}, traceReached: true}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if slices.IsSorted(s.states.shape.columns) {
		t.Fatal("the order of the columns is the same")
	}
	if tr := r.Reached[2]; tr == nil || fmt.Sprint(tr.States) != "[[0 0] [0 1] [0 2] [0 3] [0 4]]" {
		t.Errorf("got %+v", r)
	}
}

// TestSearchWithSmallTables repeats the most important tests with tables that flush all the time.
func TestSearchWithSmallTables(t *testing.T) {
	tiny(t)
	t.Run("reference", TestSearchAgainstReference)
	t.Run("result", TestSameResult)
	t.Run("random", TestTracesOfRandom)
	t.Run("graph", TestGraph)
	t.Run("mistakes", TestMistakes)
}

// TestTracesOfRandom compares searches of random specs with the simple one, including their traces.
func TestTracesOfRandom(t *testing.T) {
	long := 0
	for seed := range uint64(200) {
		t.Run(strconv.Itoa(int(seed)), func(t *testing.T) {
			p := randomProgram(t, 9000+seed)
			_, _, states := reference(t, p)
			for _, o := range []Options{{Workers: 1}, {Workers: 3}, {Workers: 2, noSkip: true}} {
				s, _, err := runSearch(t.Context(), p, o, nil)
				if err != nil {
					t.Fatal(err)
				}
				for _, i := range []int{0, len(states) / 2, len(states) - 1} {
					want := states[i].way()
					ends := []exec.State{states[i].state}
					// The later ones of the same level must not count.
					for j := i + 1; j < min(len(states), i+3); j++ {
						if len(states[j].way()) == len(want) {
							ends = append(ends, states[j].state)
						}
					}
					checkWay(t, s, ends, want)
					if len(want) > 2 {
						long++
					}
				}
			}
		})
	}
	if long < 300 {
		t.Errorf("only %d traces have more than 2 states", long)
	}
}

// checkWay compares the trace of a search to the first one of some states.
func checkWay(t *testing.T, s *search, ends []exec.State, want []string) {
	t.Helper()
	found, row := s.states.like(), make([]uint32, len(s.vars))
	for _, end := range ends {
		if s.vars.find(row, end, nil, nil) {
			found.add(0, row)
		}
	}
	trace := onlyTraces(t, s, []int{len(want) - 1}, found)[0]
	var got []string
	for _, st := range trace.States {
		got = append(got, text(st))
	}
	if !slices.Equal(got, want) {
		t.Fatalf("the way is\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
}

// ran returns how many branches the workers have run, in the search and backward.
func (s *search) ran() (n int) {
	for _, w := range s.workers {
		for _, ran := range w.ran {
			n += ran
		}
	}
	return n
}

// onlyTraces returns the traces to some states after a search. Finding them must not add any values: after a limit, there could be more than there is memory for.
// And it must not run more than the search did.
func onlyTraces(t *testing.T, s *search, depths []int, ends ...*table) (traces []*Trace) {
	t.Helper()
	values := func() (n int) {
		for i := range s.vars {
			n += int(s.vars[i].vals.n)
		}
		return n
	}
	before, ran := values(), s.ran()
	s.ends = nil
	for i, end := range ends {
		traces = append(traces, s.trace(end, depths[i], nil))
	}
	if err := s.findTraces(t.Context()); err != nil {
		t.Fatal(err)
	}
	if after := values(); after != before {
		t.Fatalf("there are %d values after the trace, and %d before it", after, before)
	}
	forward := 0
	for _, e := range s.ends {
		forward += e.depth * len(s.step)
	}
	if n := s.ran() - ran; n > ran+forward && len(s.workers) == 1 {
		// With several workers, chance decides how far each comes.
		t.Fatalf("the search ran %d branches, and the traces %d", ran, n)
	}
	for _, trace := range traces {
		checkSteps(t, s, trace)
	}
	return traces
}

// checkSteps checks that each step of a trace is there, and that the trace explains it, and not a step to the same state from elsewhere.
func checkSteps(t *testing.T, s *search, trace *Trace) {
	t.Helper()
	var from exec.State
	for i, to := range trace.States {
		condition, branches := Step, s.step
		if i == 0 {
			condition, branches = Init, s.init
		}
		got := events(trace.Steps[i], true)
		if len(to) > 0 && trace.Steps[i] == nil {
			t.Fatalf("the step from %v to %v has no explanation", from, to)
		}
		var ways []string
		for j, b := range branches {
			found := false
			_ = s.workers[0].Next(b, from, func(next exec.State) { found = found || slices.EqualFunc(next, to, value.Equal) })
			if found {
				ways = append(ways, events(s.explainTo(condition, j, from, to), true))
			}
		}
		// Only the last step after a limit can be another one than the first.
		if !slices.Contains(ways, got) || i != s.unfinished && got != ways[0] {
			t.Fatalf("the step from %v to %v is\n%s\nwant one of\n%s", from, to, got, strings.Join(ways, "\n\n"))
		}
		from = to
	}
}

// TestTwoTracesAfterLimit has two traces to the same state. The search ends before it runs viaG and viaH, so it does not know that they lead there.
func TestTwoTracesAfterLimit(t *testing.T) {
	p, err := program(t, `module main { var a: int var b: int var u: int
  action goTo(x: int): bool = all { a' = x, b' = 0, u' = 0 }
  action init = goTo(0)
  action other = all { a == 2, goTo(3) }
  action viaG = all { a == 1, b == 0, goTo(3) }
  action viaH = all { a == 1, goTo(4) }
  action many = { nondet i = 100.to(5000).oneOf() all { a == 5, goTo(i) } }
  action step = any { other, viaG, viaH, all { a == 0, goTo(1) }, all { a == 0, goTo(2) }, all { a == 0, goTo(5) }, many }
  val both = a != 3 and a != 4
  val one = a != 3 }`, "both", "one")
	if err != nil {
		t.Fatal(err)
	}
	for _, limit := range []int{50, 1000, 4000, 0} {
		for _, workers := range []int{1, 3} {
			s, r, err := runSearch(t.Context(), p, Options{Invariants: []int{2, 3}, MaxStates: limit, Workers: workers}, nil)
			if err != nil {
				t.Fatal(err)
			}
			if len(r.Violated) != 2 || (r.Limit == StatesLimit) != (limit > 0) {
				t.Errorf("limit %d: got %+v", limit, r)
			}
			for _, trace := range r.Violated {
				checkSteps(t, s, trace)
			}
		}
	}
}

// TestTraceWithoutExhaustedBranches checks that a trace does not run a branch at each step that the search ran only once, since it reads a variable that stays the same.
func TestTraceWithoutExhaustedBranches(t *testing.T) {
	for name, steps := range map[string]string{
		"no state of the level uses it": "{ nondet i = 1.to(100).oneOf() all { a == 0, a' = -i, clock' = 0 } }, all { a >= 0, a' = a, clock' = clock + 1 }",
		// The last branch reads only a, as the first one does, and also leads to an end.
		"another state uses its group":       "{ nondet i = 1.to(100).oneOf() all { a == 0, i < 0, a' = i, clock' = 0 } }, all { a == 0, a' = a, clock' = clock + 1 }, all { a < 1000, a' = a + 1, clock' = 0 }",
		"two branches of a group come first": "{ nondet i = 1.to(100).oneOf() all { a == 0, i < 0, a' = i, clock' = 0 } }, all { a < 100, a' = a + 1, clock' = 0 }, all { a == 0, a' = a, clock' = clock + 1 }",
		"the first branch leads on":          "all { a == 0, a' = a, clock' = clock + 1 }, { nondet i = 1.to(100).oneOf() all { a == 0, i < 0, a' = i, clock' = 0 } }",
	} {
		p, err := program(t, `module main { var a: int var clock: int
  action init = all { a' = 0, clock' = 0 }
  action step = any { `+steps+` }
  val early = clock < 300 and a < 300 }`, "early")
		if err != nil {
			t.Fatal(err)
		}
		for _, limit := range []int{0, 350} {
			s, r, err := runSearch(t.Context(), p, Options{Invariants: []int{2}, Workers: 1, MaxStates: limit}, nil)
			if err != nil {
				t.Fatal(err)
			}
			if tr := r.Violated[2]; limit == 0 && (tr == nil || len(tr.States) != 301) {
				t.Fatalf("%s: got %+v", name, r)
			}
			n := 0
			for _, w := range s.workers {
				n += w.ran[0]
			}
			if tr := r.Violated[2]; tr != nil {
				// Only the branches that leave out clock have a table, and all of them share it.
				most := len(tr.States) - 1
				if name == "the first branch leads on" {
					most = 0
				}
				if s.looks > most || s.looks == 0 && most > 0 {
					t.Errorf("%s, limit %d: a trace looked %d times whether a branch had run, want at most %d", name, limit, s.looks, most)
				}
			}
			// If the first branch reads only a, a trace runs it again on each value of a, and forward once for each value on the way.
			if ran := s.groups[0].ran; ran != nil && n > 2*ran.n+1 {
				t.Errorf("%s, limit %d: the first branch ran %d times, want at most %d", name, limit, n, 2*ran.n+1)
			}
		}
	}
}

// TestNextFromTwoStates checks that two traces that come to a state from different ones explain their own step. After a limit, this depends on the workers.
func TestNextFromTwoStates(t *testing.T) {
	p, err := program(t, `module main { var a: int
  action init = a' = 0
  action left = all { a == 1, a' = 3 }
  action right = all { a == 2, a' = 3 }
  action step = any { all { a == 0, a' = 1 }, all { a == 0, a' = 2 }, left, right } }`)
	if err != nil {
		t.Fatal(err)
	}
	s, _, err := runSearch(t.Context(), p, Options{Workers: 1}, nil)
	if err != nil {
		t.Fatal(err)
	}
	known := map[taken]*state{}
	for range 2 {
		for a, want := range map[int]string{1: "left", 2: "right"} {
			from := &state{values: exec.State{value.Int(a)}, row: make([]uint32, 1)}
			if !s.vars.find(from.row, from.values, nil, nil) {
				t.Fatal("no number")
			}
			to := s.next(from, 0, s.states.runs, -1, known)
			if got := events(to.events, false); text(to.values) != "[3]" || got != want {
				t.Errorf("from %d: %v with %q, want %q", a, to.values, got, want)
			}
		}
	}
}

// TestTraceAfterLimitIsQuick checks that goint does not run the steps that the search did not come to, for a trace. If it does, most of these tests never end.
func TestTraceAfterLimitIsQuick(t *testing.T) {
	f := leastFlush
	defer func() { leastFlush = f }()
	leastFlush = 1 << 12
	const three = "var a: int var b: int var c: int "
	for name, c := range map[string]struct {
		spec, property string
		limit          int
	}{
		"level": {three + `action init = all { a' = 0, b' = 0, c' = 0 }
			action step = { nondet i = 1.to(100).oneOf() any {
				all { a == 0, a' = i, b' = b, c' = c }, all { a > 0, b == 0, b' = i, a' = a, c' = c }, all { a > 0, b > 0, c' = i, a' = a, b' = b } } }`, "c == 0", 50_000},
		"huge step": {`var a: int action init = a' = 0 action step = { nondet i = 0.to(2^62).oneOf() a' = a + i }`, "a < 1000", 20_000},
		"huge init": {`var a: int action init = { nondet i = 0.to(2^62).oneOf() a' = i } action step = a' = a`, "a < 1000", 20_000},
		// The search does not come to the end of the first branch, and finds the violation with the second.
		"huge branch before": {`var a: int var b: int action init = { nondet i = 0.to(40).oneOf() all { a' = i, b' = 0 } }
			action step = any { all { a == 40, nondet i = 100.to(2^62).oneOf() all { a' = i, b' = 0 } }, all { a == 0, a' = 50, b' = 0 } }`, "a != 50", 20_000},
		// It does not come to other at all, since the last branch reads the same variables as the first one, and so runs before it.
		"huge branch left out": {three + `action init = { nondet i = 0.to(9).oneOf() all { a' = 0, b' = i, c' = 0 } }
			action other = all { a == 0, nondet i = 1.to(2^62).oneOf() all { a' = i, b' = b, c' = c } }
			action step = any { all { a == 0, a' = 1, b' = b, c' = 0 }, other, all { a == 0, nondet i = 1.to(2^62).oneOf() all { a' = -i, b' = b, c' = 1 } } }`, "c == 0", 20_000},
		// No step reads b, so the search runs only a hundredth of the states. With more values than a, b is the last column.
		"record": {`var a: int var b: int action init = { nondet i = 0.to(49).oneOf() nondet j = 0.to(99).oneOf() all { a' = i, b' = j } }
			action step = { nondet i = 100.to(149).oneOf() nondet j = 0.to(9).oneOf() all { a < 100, a' = a * 1000 + i, b' = j } }`, "a < 47000", 28_600},
		// The level before the last one comes from two flushes. The second one has smaller rows, but the search ran them later.
		"rows": {`var a: int var b: int action init = { nondet i = 0.to(1).oneOf() all { a' = 7, b' = i } }
			action step = any {
				all { a == 7, b == 0, nondet i = 10.to(20000).oneOf() all { a' = 5, b' = i } },
				all { a == 7, b == 1, nondet i = 30000.to(30010).oneOf() all { a' = 7, b' = i } },
				all { a == 5, b >= 10, nondet i = 1.to(2^62).oneOf() all { a' = 1, b' = -i } },
				all { a == 7, b >= 10, nondet i = 1.to(2^62).oneOf() all { a' = 2, b' = -i } } }`, "a != 1", 40_000},
		// The last level changes which order of the columns is the best.
		"order": {`var a: int var b: int action init = { nondet i = 0.to(99).oneOf() nondet j = 0.to(9).oneOf() all { a' = i, b' = j } }
			action step = { nondet k = 1.to(100).oneOf() all { b < 10, a' = a, b' = 1000 + k * 10 + b } }`, "not(b >= 10 and a == 70)", 15_000},
	} {
		t.Run(name, func(t *testing.T) {
			p, err := program(t, "module main { "+c.spec+"\n val none = "+c.property+"\n val some = not(none) }", "none", "some")
			if err != nil {
				t.Fatal(err)
			}
			for _, workers := range []int{1, 4} {
				search := 0
				for _, o := range []Options{{}, {Invariants: []int{2}}, {Observations: []int{3}, StopWhenReached: true}} {
					o.Workers, o.MaxStates = workers, c.limit
					ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
					defer cancel()
					s, r, err := runSearch(ctx, p, o, nil)
					if err != nil {
						t.Fatal(err)
					}
					if r.Limit != StatesLimit {
						t.Fatalf("got %+v", r)
					}
					if len(o.Invariants)+len(o.Observations) == 0 {
						search = s.ran()
						continue
					}
					if len(r.Violated)+len(r.Reached) != 1 {
						// Chance decides which states several workers find.
						if workers == 1 {
							t.Fatalf("got %+v", r)
						}
						continue
					}
					if all := s.ran(); all > 3*search && workers == 1 {
						// With several workers, chance decides how many steps each search runs. It is enough that they end.
						t.Errorf("%d workers: the search ran %d steps, and %d with the trace", workers, search, all)
					}
				}
			}
		})
	}
}

// TestKnown checks states that the search does not have. A value can have a number that no state uses, and that is too long for the shape.
func TestKnown(t *testing.T) {
	p, err := program(t, "module main { var x: int var y: int action init = all { x' = 0, y' = 0 } action step = all { x < 3, x' = x + 1, y' = y } }")
	if err != nil {
		t.Fatal(err)
	}
	s, _, err := runSearch(t.Context(), p, Options{Workers: 1}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if n := s.vars[0].of(value.Int(9)); n != 4 {
		t.Fatalf("the next number is %d", n)
	}
	w := s.workers[0]
	for x, want := range map[int]bool{0: true, 3: true, 7: false, 9: false} {
		if got := s.known(w, exec.State{value.Int(x), value.Int(0)}, nil, nil); got != want {
			t.Errorf("%d is known: %v, want %v", x, got, want)
		}
	}
}

// TestLimitsOfRandom ends searches of random specs anywhere. Each state that a search has must be at the right level, and its trace a
// real one: from the first state on, there can be ways to it that the search has not seen. It looks for several traces at once.
func TestLimitsOfRandom(t *testing.T) {
	b, f, l := leastBatch, leastFlush, levelsAtOnce
	defer func() { leastBatch, leastFlush, levelsAtOnce = b, f, l }()
	limited, first, traces := 0, 0, 0
	for seed := range uint64(300) {
		p := randomProgram(t, 50_000+seed)
		depth, _, states := reference(t, p)
		r := rand.New(rand.NewPCG(seed, 1))
		for range 6 {
			leastBatch, leastFlush, levelsAtOnce = b, f, l
			if r.IntN(2) == 0 {
				leastBatch, leastFlush, levelsAtOnce = 1+r.IntN(4), 1+r.IntN(8), 1+r.IntN(3)
			}
			o := Options{Workers: 1 + r.IntN(5), MaxStates: r.IntN(len(states) + 2), MaxSteps: r.IntN(6)}
			s, got, err := runSearch(t.Context(), p, o, nil)
			if err != nil {
				t.Fatal(err)
			}
			if got.Limit == StatesLimit {
				limited++
				if got.Depth == 1 {
					first++
				}
			}
			least, most := 0, 0
			for _, d := range depth {
				if d < got.Depth {
					least++
				}
				if d <= got.Depth {
					most++
				}
			}
			if got.Limit != StatesLimit {
				least = most
			}
			if got.States < least || got.States > most {
				t.Fatalf("seed %d, %+v: %d states with up to %d steps, want %d to %d", seed, o, got.States, got.Depth, least, most)
			}
			rows, row := checkRuns(t, s.states, s.states.runs), make([]uint32, len(s.vars))
			var names []string
			var depths []int
			var ends []*table
			for i := r.IntN(4); i < len(states); i += 1 + len(states)/4 {
				if !s.vars.find(row, states[i].state, nil, nil) {
					continue
				}
				level, ok := rows[fmt.Sprint(row)]
				if !ok {
					continue
				}
				name := text(states[i].state)
				if int(level) != depth[name] {
					t.Fatalf("seed %d, %+v: %s is at level %d, want %d", seed, o, name, level, depth[name])
				}
				end := s.states.like()
				end.add(0, row)
				names, depths, ends = append(names, name), append(depths, int(level)), append(ends, end)
			}
			for i, trace := range onlyTraces(t, s, depths, ends...) {
				traces++
				if n := len(trace.States); n != depths[i]+1 || text(trace.States[n-1]) != names[i] {
					t.Fatalf("seed %d, %+v: the way to %s is %v", seed, o, names[i], trace.States)
				}
			}
		}
	}
	if limited < 500 || first < 100 || traces < 2000 {
		t.Errorf("%d searches ended at the limit, %d in the first step, and there were %d traces", limited, first, traces)
	}
}

// TestNoTraceForNobody checks that a search does not look for a trace to an observation if nobody asks for one: this takes about as long as the search.
func TestNoTraceForNobody(t *testing.T) {
	p, err := program(t, "module main { var x: int action init = x' = 0 action step = all { x < 9, x' = x + 1 } val seen = x == 5 val small = x < 7 }", "seen", "small")
	if err != nil {
		t.Fatal(err)
	}
	for _, stop := range []bool{false, true} {
		s, r, err := runSearch(t.Context(), p, Options{Observations: []int{2}, Invariants: []int{3}, StopWhenReached: stop}, nil)
		if err != nil {
			t.Fatal(err)
		}
		if tr := r.Reached[2]; tr == nil || len(s.ends) != 1 || stop != (len(tr.States) == 6) || stop == (len(r.Violated) == 1) {
			t.Errorf("stop %v: %d traces, %+v", stop, len(s.ends), r)
		}
	}
}

// TestCancelTraces ends the context while goint looks for traces.
func TestCancelTraces(t *testing.T) {
	const last = 2000
	p, err := program(t, fmt.Sprintf(`module main { var x: int var y: int
  action init = all { x' = 0, y' = 0 }
  action step = any { all { x < %d, x' = x + 1, y' = y }, all { y < 9, y' = y + 1, x' = x } } }`, last))
	if err != nil {
		t.Fatal(err)
	}
	s, r, err := runSearch(t.Context(), p, Options{Workers: 3}, nil)
	if err != nil {
		t.Fatal(err)
	}
	row := make([]uint32, 2)
	if !s.vars.find(row, exec.State{value.Int(last), value.Int(9)}, nil, nil) || r.Depth != last+9 {
		t.Fatal("the last state is not there")
	}
	find := func(ctx context.Context) error {
		s.ends = nil
		s.stop.Store(false)
		s.late.Store(false)
		end := s.states.like()
		end.add(0, row)
		s.trace(end, r.Depth, nil)
		defer s.stopWith(ctx)()
		return s.findTraces(ctx)
	}
	start := time.Now()
	if err := find(t.Context()); err != nil {
		t.Fatal(err)
	}
	took := time.Since(start)
	canceled := 0
	for n := range 20 {
		ctx, cancel := context.WithCancel(t.Context())
		if n == 0 {
			cancel()
		}
		timer := time.AfterFunc(took*time.Duration(n)/20, cancel)
		err := find(ctx)
		timer.Stop()
		cancel()
		switch {
		case errors.Is(err, context.Canceled):
			canceled++
		case err != nil || n == 0:
			t.Errorf("%d: got %v", n, err)
		}
	}
	t.Logf("%d were canceled. Without that, it takes %v", canceled, took)

	// The way forward is too quick to end it by chance.
	if err := find(t.Context()); err != nil {
		t.Fatal(err)
	}
	s.stop.Store(true)
	if at := s.next(&state{}, 0, s.ends[0].ways[0], -1, map[taken]*state{}); at != nil {
		t.Errorf("it goes on to %v", at.values)
	}
}

// TestWideSteps checks that the workers stop soon if single states lead to many others that the search knows: these are in memory until the next flush.
func TestWideSteps(t *testing.T) {
	f := leastFlush
	defer func() { leastFlush = f }()
	leastFlush = 1 << 8
	// 500 states lead to 2000 others each, which are different for 20 of them in a row.
	const wide, all, workers = 2000, 40_000, 4
	p, err := program(t, fmt.Sprintf(`module main { var x: int var y: int
  action init = any { { nondet i = 0.to(%d - 1).oneOf() all { x' = i, y' = 0 } }, { nondet i = 0.to(499).oneOf() all { x' = i, y' = 1 } } }
  action step = { nondet i = 0.to(%d - 1).oneOf() all { y == 1, x' = (x * %d + i) %% %d, y' = 0 } } }`, all, wide, wide, all))
	if err != nil {
		t.Fatal(err)
	}
	s, r, err := runSearch(t.Context(), p, Options{Workers: workers}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if r.States != all+500 || !r.Complete {
		t.Errorf("got %+v", r)
	}
	for i := range s.states.batches {
		// The table waits for all/8 rows. A batch says how many it has after twice as many, and then makes room for twice as many again.
		b, most := &s.states.batches[i], 4*(all/8)+wide
		if n := cap(b.keys) / b.shape.words; n > most {
			t.Errorf("the batch of worker %d had %d rows, want at most %d", i, n, most)
		}
	}
}

// TestMaxStatesIsClose checks how far a search goes beyond the limit if there are always many more states.
func TestMaxStatesIsClose(t *testing.T) {
	p, err := program(t, `module main { var x: int -> int
  action init = x' = 1.to(12).mapBy(i => 0)
  action step = { nondet i = 1.to(12).oneOf() x' = x.setBy(i, n => n + 1) } }`)
	if err != nil {
		t.Fatal(err)
	}
	for _, limit := range []int{10_000, 50_000, 100_000, 200_000} {
		r, err := Run(t.Context(), p, Options{MaxStates: limit, Workers: 8})
		if err != nil {
			t.Fatal(err)
		}
		if r.States <= limit || r.States > limit+limit/20+1000 || r.Limit != StatesLimit {
			t.Errorf("%d states for the limit %d", r.States, limit)
		}
	}
}
