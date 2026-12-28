package check

import (
	"math/bits"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// The store numbers the different values of each variable, and keeps a state as a row of
// these numbers. Most states differ from others in a few variables only, so this takes much
// less memory than the values. A row has only as many bits for a number as the search has
// needed so far. The rows have no pointers, so the garbage collector does not look into
// them. Nothing is lost: two states are the same if and only if their rows are.
//
// The numbers depend on which worker comes first. So they say whether two values are
// equal, and nothing else may depend on them.

const (
	pageBits = 9
	pageSize = 1 << pageBits
)

// list only grows, and its elements never move. So one goroutine can read those that it
// knows about while another one adds more.
type list[T any] struct {
	pages atomic.Pointer[[]*[pageSize]T]
	n     uint32
}

func (l *list[T]) at(i uint32) *T { return &(*l.pages.Load())[i>>pageBits][i%pageSize] }

func (l *list[T]) add(v T) uint32 {
	i := l.n
	if i%pageSize == 0 {
		var pages []*[pageSize]T
		if old := l.pages.Load(); old != nil {
			pages = *old
		}
		pages = append(pages, new([pageSize]T))
		l.pages.Store(&pages)
	}
	*l.at(i) = v
	l.n++
	return i
}

// index finds the place of something in a list by its hash. Only one goroutine may add places at a time, but others can
// look for some meanwhile. They may miss what is just being added.
type index struct {
	slots atomic.Pointer[slots]
	n     int
}

// slots are in groups of 8. Most of the time, the tags of a single group say where to look, or that there is nothing.
type slots struct {
	// tags has a byte for each slot of a group: a part of the hash with the highest bit set, or 0 if the slot is empty.
	tags []atomic.Uint64
	// places has the place of each slot. It is there before the tag.
	places []uint32
}

const (
	lowBits  = 0x0101010101010101
	highBits = 0x8080808080808080
)

// tag returns a part of a hash that does not say which group is the first one. The highest bits are 0 after split.
func tag(h uint64) uint64 { return h>>48&0x7f | 0x80 }

func (x *index) find(h uint64, same func(place uint32) bool) (uint32, bool) {
	s := x.slots.Load()
	if s == nil {
		return 0, false
	}
	mask := uint64(len(s.tags) - 1)
	for g := h & mask; ; g = (g + 1) & mask {
		tags := s.tags[g].Load()
		// This has the highest bit of each byte that is the tag. It can have that of another tag, too, but not that of an empty slot.
		d := tags ^ lowBits*tag(h)
		for m := (d - lowBits) &^ d & highBits; m != 0; m &= m - 1 {
			i := g*8 + uint64(bits.TrailingZeros64(m)/8)
			if p := s.places[i]; same(p) {
				return p, true
			}
		}
		if ^tags&highBits != 0 {
			return 0, false
		}
	}
}

// add adds a place that find does not find. hash returns the hash of an earlier one.
func (x *index) add(h uint64, place uint32, hash func(place uint32) uint64) {
	s := x.slots.Load()
	if s == nil || 8*(x.n+1) > 7*len(s.places) {
		// The number of groups stays a power of 2, for the mask.
		groups := 1
		if s != nil {
			groups = 2 * len(s.tags)
		}
		larger := &slots{make([]atomic.Uint64, groups), make([]uint32, 8*groups)}
		if s != nil {
			for g := range s.tags {
				for m := s.tags[g].Load() & highBits; m != 0; m &= m - 1 {
					p := s.places[g*8+bits.TrailingZeros64(m)/8]
					larger.put(hash(p), p)
				}
			}
		}
		s = larger
		x.slots.Store(s)
	}
	s.put(h, place)
	x.n++
}

func (s *slots) put(h uint64, p uint32) {
	mask := uint64(len(s.tags) - 1)
	for g := h & mask; ; g = (g + 1) & mask {
		tags := s.tags[g].Load()
		if free := ^tags & highBits; free != 0 {
			i := bits.TrailingZeros64(free) / 8
			s.places[int(g)*8+i] = p
			s.tags[g].Store(tags | tag(h)<<(8*i))
			return
		}
	}
}

const (
	shardBits  = 8
	shardCount = 1 << shardBits
)

// hashMask is for tests: with fewer bits, different states have the same hash.
var hashMask = ^uint64(0)

// split makes a shard and a hash for the index in it out of a hash.
func split(h uint64) (shard uint32, rest uint64) {
	h = value.Mix(0, h) & hashMask
	return uint32(h % shardCount), h >> shardBits
}

func hashRow(row []uint32) uint64 {
	h := uint64(len(row))
	for _, n := range row {
		h = (h ^ uint64(n)) * 0x9e3779b97f4a7c15
		h ^= h >> 32
	}
	return h
}

// numbers gives the different values of a variable their numbers, from 0 on without a gap.
type numbers struct {
	mu     sync.Mutex
	vals   list[value.Value]
	shards [shardCount]struct {
		mu    sync.Mutex
		index index
	}
}

func (n *numbers) of(v value.Value) uint32 {
	shard, h := split(v.Hash())
	s := &n.shards[shard]
	same := func(i uint32) bool { return value.Equal(n.value(i), v) }
	if i, ok := s.index.find(h, same); ok {
		return i
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	// Another worker may have added it.
	if i, ok := s.index.find(h, same); ok {
		return i
	}
	n.mu.Lock()
	i := n.vals.add(v)
	n.mu.Unlock()
	s.index.add(h, i, func(i uint32) uint64 {
		_, h := split(n.value(i).Hash())
		return h
	})
	return i
}

func (n *numbers) value(i uint32) value.Value { return *n.vals.at(i) }

// layout says where a packed row has the number of each variable. Behind them, it has a
// field for the branch that led to the state. This one does not count when the store compares
// states.
type layout struct {
	fields []field
	// words is the length of a packed row.
	words int
}

// field is a part of a word. A number is never in two words.
type field struct {
	word         uint32
	shift, width uint8
}

// newLayout returns a layout with fields of so many bits, each up to 32.
func newLayout(widths []uint8) *layout {
	l := &layout{fields: make([]field, len(widths))}
	order := make([]int, len(widths))
	for i := range order {
		order[i] = i
	}
	// With the widest ones first, the others fill what these leave.
	slices.SortStableFunc(order, func(a, b int) int { return int(widths[b]) - int(widths[a]) })
	var used []uint8
	for _, i := range order {
		w := slices.IndexFunc(used, func(u uint8) bool { return u+widths[i] <= 32 })
		if w < 0 {
			w, used = len(used), append(used, 0)
		}
		l.fields[i] = field{uint32(w), used[w], widths[i]}
		used[w] += widths[i]
	}
	l.words = len(used)
	return l
}

func (f field) get(packed []uint32) uint32 {
	// A shift of a uint64 by up to 32 bits keeps what the mask needs.
	return uint32(uint64(packed[f.word]) >> f.shift & (1<<f.width - 1))
}

// set sets a field that is 0.
func (f field) set(packed []uint32, n uint32) { packed[f.word] |= n << f.shift }

func (l *layout) branch() field { return l.fields[len(l.fields)-1] }

// fits reports whether each number has enough bits.
func (l *layout) fits(row []uint32) bool {
	for i, n := range row {
		if bits.Len32(n) > int(l.fields[i].width) {
			return false
		}
	}
	return true
}

// pack sets packed, which is all 0, to a row that fits.
func (l *layout) pack(packed, row []uint32) {
	for i, n := range row {
		l.fields[i].set(packed, n)
	}
}

func (l *layout) unpack(row, packed []uint32) {
	for i := range row {
		row[i] = l.fields[i].get(packed)
	}
}

func (l *layout) equal(packed, row []uint32) bool {
	for i, n := range row {
		if l.fields[i].get(packed) != n {
			return false
		}
	}
	return true
}

// page has pageSize packed rows with the same layout.
type page struct {
	*layout
	data []uint32
}

func newPage(l *layout) *page { return &page{l, make([]uint32, pageSize*l.words)} }

func (p *page) row(i uint32) []uint32 { return p.data[int(i)*p.words : int(i+1)*p.words] }

// ref says where the store has a state: the shard, and the place in it.
type ref uint32

const noRef = ^ref(0)

// maxPlaces is how many states a shard can have, so that each has a ref, and noRef is not
// one of them. Only tests change it.
var maxPlaces uint32 = 1<<(32-shardBits) - 1

func (r ref) shard() uint32 { return uint32(r) % shardCount }
func (r ref) place() uint32 { return uint32(r) >> shardBits }

func refOf(shard, place uint32) ref { return ref(place<<shardBits | shard) }

// step says how the search found a state. If it finds a state in several ways, the first
// one in the order of a single worker counts.
type step struct {
	// from is the place of the state before in its level.
	from uint32
	// branch is the branch of the action, and nth the number of the step in it.
	branch, nth uint32
}

func (s step) before(t step) bool {
	if s.from != t.from {
		return s.from < t.from
	}
	if s.branch != t.branch {
		return s.branch < t.branch
	}
	return s.nth < t.nth
}

// store has all states that the search found.
type store struct {
	vars []numbers
	// layout is for new pages. Its fields only get wider.
	layout atomic.Pointer[layout]
	mu     sync.Mutex
	shards [shardCount]shard
}

type shard struct {
	mu    sync.Mutex
	index index
	n     uint32
	// A reader needs no lock for a state that it knows about. Another goroutine can add a
	// state to the same page, or replace a page by one with wider fields.
	pages atomic.Pointer[[]*page]
	// parents has the state before each of those that next returned, and steps how the
	// search found each of the others. The branch gets into the row when it is certain.
	parents list[ref]
	steps   []step
	// memory is for a row.
	memory []uint32
}

// newStore returns a store for states that come from so many branches.
func newStore(vars, branches int) *store {
	s := &store{vars: make([]numbers, vars)}
	widths := make([]uint8, vars+1)
	widths[vars] = uint8(bits.Len(uint(max(1, branches) - 1)))
	s.layout.Store(newLayout(widths))
	for i := range s.shards {
		s.shards[i].memory = make([]uint32, vars)
	}
	return s
}

// number sets row to the numbers of a state. before is a state with a known row that most
// values come from.
func (s *store) number(row []uint32, st, before exec.State, beforeRow []uint32) {
	for i, v := range st {
		if before != nil && v == before[i] {
			row[i] = beforeRow[i]
		} else {
			row[i] = s.vars[i].of(v)
		}
	}
}

// add adds a state, and returns its place. isNew reports whether the store did not have it.
// The place is noRef if there is no space for it.
func (s *store) add(row []uint32, st step) (at ref, isNew bool) {
	k, h := split(hashRow(row))
	sh := &s.shards[k]
	sh.mu.Lock()
	defer sh.mu.Unlock()
	same := func(i uint32) bool {
		l, packed := sh.packed(i)
		return l.equal(packed, row)
	}
	if i, ok := sh.index.find(h, same); ok {
		// Another worker may have found it in the same level, but later in the order.
		if old := sh.parents.n; i >= old && st.before(sh.steps[i-old]) {
			sh.steps[i-old] = st
		}
		return refOf(k, i), false
	}
	if sh.n >= maxPlaces {
		return noRef, false
	}
	i := sh.n
	sh.put(s, row)
	sh.n++
	sh.steps = append(sh.steps, st)
	sh.index.add(h, i, func(i uint32) uint64 {
		l, packed := sh.packed(i)
		l.unpack(sh.memory, packed)
		_, h := split(hashRow(sh.memory))
		return h
	})
	return refOf(k, i), true
}

// put sets the row at place n.
func (sh *shard) put(s *store, row []uint32) {
	var pages []*page
	if old := sh.pages.Load(); old != nil {
		pages = *old
	}
	at := sh.n % pageSize
	if at == 0 {
		pages = append(pages, newPage(s.layoutFor(row)))
		sh.pages.Store(&pages)
	}
	last := pages[len(pages)-1]
	if !last.fits(row) {
		wider := newPage(s.layoutFor(row))
		for i := range at {
			last.unpack(sh.memory, last.row(i))
			wider.pack(wider.row(i), sh.memory)
			wider.branch().set(wider.row(i), last.branch().get(last.row(i)))
		}
		// Others may be reading the old list and the old page.
		pages = slices.Clone(pages)
		pages[len(pages)-1] = wider
		sh.pages.Store(&pages)
		last = wider
	}
	last.pack(last.row(at), row)
}

// layoutFor returns a layout that a row fits, for a new page.
func (s *store) layoutFor(row []uint32) *layout {
	if l := s.layout.Load(); l.fits(row) {
		return l
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	var widths []uint8
	for _, f := range s.layout.Load().fields {
		widths = append(widths, f.width)
	}
	for i, n := range row {
		widths[i] = max(widths[i], uint8(bits.Len32(n)))
	}
	l := newLayout(widths)
	s.layout.Store(l)
	return l
}

func (sh *shard) packed(place uint32) (*layout, []uint32) {
	p := (*sh.pages.Load())[place>>pageBits]
	return p.layout, p.row(place % pageSize)
}

// packed returns the row of a state, and its layout.
func (s *store) packed(r ref) (*layout, []uint32) { return s.shards[r.shard()].packed(r.place()) }

// value returns the value of a variable in a state, and its number.
func (s *store) value(r ref, variable int) (value.Value, uint32) {
	l, packed := s.packed(r)
	n := l.fields[variable].get(packed)
	return s.vars[variable].value(n), n
}

// read sets st to a state, and row to its numbers.
func (s *store) read(r ref, st exec.State, row []uint32) {
	l, packed := s.packed(r)
	l.unpack(row, packed)
	for i, n := range row {
		st[i] = s.vars[i].value(n)
	}
}

// origin returns the state before one that next has returned, or noRef for an initial one, and
// the branch between them.
func (s *store) origin(r ref) (parent ref, branch int) {
	l, packed := s.packed(r)
	return *s.shards[r.shard()].parents.at(r.place()), int(l.branch().get(packed))
}

// next returns the states since the last call, in the order of a single worker. last is
// what it returned then, or nil if these are the initial states.
func (s *store) next(last []ref) []ref {
	// at has where the states that come from each state start in the level.
	at := make([]uint32, max(1, len(last))+1)
	for i := range s.shards {
		for _, st := range s.shards[i].steps {
			at[st.from+1]++
		}
	}
	for i := range at[1:] {
		at[i+1] += at[i]
	}
	level := make([]ref, at[len(at)-1])
	end := slices.Clone(at)
	for i := range s.shards {
		sh := &s.shards[i]
		for j, st := range sh.steps {
			level[end[st.from]] = refOf(uint32(i), sh.parents.n+uint32(j))
			end[st.from]++
		}
	}
	stepTo := func(r ref) step {
		sh := &s.shards[r.shard()]
		return sh.steps[r.place()-sh.parents.n]
	}
	for i := range at[1:] {
		slices.SortFunc(level[at[i]:at[i+1]], func(a, b ref) int {
			if stepTo(a).before(stepTo(b)) {
				return -1
			}
			return 1
		})
	}
	for i := range s.shards {
		sh := &s.shards[i]
		for _, st := range sh.steps {
			parent := noRef
			if last != nil {
				parent = last[st.from]
			}
			l, packed := sh.packed(sh.parents.add(parent))
			l.branch().set(packed, st.branch)
		}
		sh.steps = sh.steps[:0]
	}
	return level
}
