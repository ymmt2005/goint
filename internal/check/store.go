package check

import (
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// The store numbers the different values of each variable, and keeps a state as a row of
// these numbers. Most states differ from others in a few variables only, so this takes much
// less memory than the values. The rows have no pointers, so the garbage collector does
// not look into them. Nothing is lost: two states are the same if and only if their rows are.
//
// The numbers depend on which worker comes first. So they say whether two values are
// equal, and nothing else may depend on them.

const (
	pageBits = 9
	pageSize = 1 << pageBits
)

// rows is a list of rows with the same number of columns. It only grows, and the rows
// never move. So one goroutine can read those that it knows about while another one adds
// more.
type rows[T any] struct {
	columns int
	pages   atomic.Pointer[[][]T]
	n       uint32
}

func (r *rows[T]) at(i uint32) []T {
	from := int(i%pageSize) * r.columns
	return (*r.pages.Load())[i>>pageBits][from : from+r.columns : from+r.columns]
}

func (r *rows[T]) add(row []T) uint32 {
	i := r.n
	if i%pageSize == 0 {
		var pages [][]T
		if old := r.pages.Load(); old != nil {
			pages = *old
		}
		pages = append(pages, make([]T, pageSize*r.columns))
		r.pages.Store(&pages)
	}
	copy(r.at(i), row)
	r.n++
	return i
}

// index finds the place of something in a list by its hash.
type index struct {
	// places has the places plus 1, and 0 where nothing is. hashes has a part of each hash.
	places, hashes []uint32
	n              int
}

func (x *index) find(h uint64, same func(place uint32) bool) (uint32, bool) {
	if len(x.places) == 0 {
		return 0, false
	}
	mask := uint64(len(x.places) - 1)
	for i := h & mask; x.places[i] != 0; i = (i + 1) & mask {
		if p := x.places[i] - 1; x.hashes[i] == uint32(h>>32) && same(p) {
			return p, true
		}
	}
	return 0, false
}

// add adds a place that find does not find. hash returns the hash of an earlier one.
func (x *index) add(h uint64, place uint32, hash func(place uint32) uint64) {
	if 4*(x.n+1) > 3*len(x.places) {
		old := x.places
		// The length stays a power of 2, for the mask.
		size := max(8, 2*len(old))
		x.places, x.hashes = make([]uint32, size), make([]uint32, size)
		for _, p := range old {
			if p != 0 {
				x.put(hash(p-1), p)
			}
		}
	}
	x.put(h, place+1)
	x.n++
}

func (x *index) put(h uint64, p uint32) {
	mask := uint64(len(x.places) - 1)
	i := h & mask
	for x.places[i] != 0 {
		i = (i + 1) & mask
	}
	x.places[i], x.hashes[i] = p, uint32(h>>32)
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

// numbers gives the different values of a variable their numbers.
type numbers struct {
	shards [shardCount]struct {
		mu    sync.RWMutex
		index index
		vals  rows[value.Value]
	}
}

func (n *numbers) of(v value.Value) uint32 {
	shard, h := split(v.Hash())
	s := &n.shards[shard]
	same := func(i uint32) bool { return value.Equal(s.vals.at(i)[0], v) }
	s.mu.RLock()
	i, ok := s.index.find(h, same)
	s.mu.RUnlock()
	if !ok {
		s.mu.Lock()
		if i, ok = s.index.find(h, same); !ok {
			i = s.vals.add([]value.Value{v})
			s.index.add(h, i, func(i uint32) uint64 {
				_, h := split(s.vals.at(i)[0].Hash())
				return h
			})
		}
		s.mu.Unlock()
	}
	if i >= 1<<(32-shardBits) {
		panic("goint: a variable has more than 2^32 values")
	}
	return i<<shardBits | shard
}

func (n *numbers) value(i uint32) value.Value {
	return n.shards[i%shardCount].vals.at(i >> shardBits)[0]
}

// ref says where the store has a state: the shard, and the place in it.
type ref uint64

const noRef = ^ref(0)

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

// origin is what the store has about a state besides its values.
type origin struct {
	parent ref
	depth  uint32
	step
}

// store has all states that the search found.
type store struct {
	vars   []numbers
	shards [shardCount]struct {
		mu      sync.Mutex
		index   index
		rows    rows[uint32]
		origins rows[origin]
		// old is how many of the states belong to a level that next returned.
		old uint32
	}
}

func newStore(vars int) *store {
	s := &store{vars: make([]numbers, vars)}
	for i := range s.shards {
		s.shards[i].rows.columns = vars
		s.shards[i].origins.columns = 1
	}
	for i := range s.vars {
		for j := range s.vars[i].shards {
			s.vars[i].shards[j].vals.columns = 1
		}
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
func (s *store) add(row []uint32, o origin) (at ref, isNew bool) {
	shard, h := split(hashRow(row))
	sh := &s.shards[shard]
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if i, ok := sh.index.find(h, func(i uint32) bool { return slices.Equal(sh.rows.at(i), row) }); ok {
		// Another worker may have found it in the same level, but later in the order.
		if old := &sh.origins.at(i)[0]; old.depth == o.depth && o.step.before(old.step) {
			*old = o
		}
		return ref(i)<<shardBits | ref(shard), false
	}
	i := sh.rows.add(row)
	sh.origins.add([]origin{o})
	sh.index.add(h, i, func(i uint32) uint64 {
		_, h := split(hashRow(sh.rows.at(i)))
		return h
	})
	return ref(i)<<shardBits | ref(shard), true
}

func (s *store) row(r ref) []uint32 { return s.shards[r%shardCount].rows.at(uint32(r >> shardBits)) }

func (s *store) origin(r ref) *origin {
	return &s.shards[r%shardCount].origins.at(uint32(r >> shardBits))[0]
}

// read sets st to the state in a row.
func (s *store) read(st exec.State, row []uint32) {
	for i, n := range row {
		st[i] = s.vars[i].value(n)
	}
}

// next returns the states since the last call, in the order of a single worker. before is
// the number of states in the level before.
func (s *store) next(before int) []ref {
	// at has where the states that come from each state start in the level.
	at := make([]uint32, before+1)
	each := func(f func(r ref, o *origin)) {
		for i := range s.shards {
			sh := &s.shards[i]
			for j := sh.old; j < sh.origins.n; j++ {
				f(ref(j)<<shardBits|ref(i), &sh.origins.at(j)[0])
			}
		}
	}
	each(func(_ ref, o *origin) { at[o.from+1]++ })
	for i := range before {
		at[i+1] += at[i]
	}
	level := make([]ref, at[before])
	end := slices.Clone(at)
	each(func(r ref, o *origin) {
		level[end[o.from]] = r
		end[o.from]++
	})
	for i := range before {
		slices.SortFunc(level[at[i]:at[i+1]], func(a, b ref) int {
			if s.origin(a).before(s.origin(b).step) {
				return -1
			}
			return 1
		})
	}
	for i := range s.shards {
		s.shards[i].old = s.shards[i].origins.n
	}
	return level
}
