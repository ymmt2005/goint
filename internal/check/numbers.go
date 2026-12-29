package check

import (
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// The search numbers the different values of each variable, and keeps a state as a row of
// these numbers. Most states differ from others in a few variables only, so this takes much
// less memory than the values. Nothing is lost: two states are the same if and only if
// their rows are.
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

type slots struct {
	// places has the places plus 1, and 0 where nothing is. tags has a part of each hash. It is there before the place.
	places []atomic.Uint32
	tags   []uint8
}

// tag returns a part of a hash that put does not use.
func tag(h uint64) uint8 { return uint8(h >> 48) }

func (x *index) find(h uint64, same func(place uint32) bool) (uint32, bool) {
	s := x.slots.Load()
	if s == nil {
		return 0, false
	}
	mask := uint64(len(s.places) - 1)
	for i := h & mask; ; i = (i + 1) & mask {
		p := s.places[i].Load()
		if p == 0 {
			return 0, false
		}
		if s.tags[i] == tag(h) && same(p-1) {
			return p - 1, true
		}
	}
}

// add adds a place that find does not find. hash returns the hash of an earlier one.
func (x *index) add(h uint64, place uint32, hash func(place uint32) uint64) {
	s := x.slots.Load()
	if s == nil || 5*(x.n+1) > 4*len(s.places) {
		// The length stays a power of 2, for the mask.
		size := 8
		if s != nil {
			size = 2 * len(s.places)
		}
		larger := &slots{make([]atomic.Uint32, size), make([]uint8, size)}
		if s != nil {
			for i := range s.places {
				if p := s.places[i].Load(); p != 0 {
					larger.put(hash(p-1), p)
				}
			}
		}
		s = larger
		x.slots.Store(s)
	}
	s.put(h, place+1)
	x.n++
}

func (s *slots) put(h uint64, p uint32) {
	mask := uint64(len(s.places) - 1)
	i := h & mask
	for s.places[i].Load() != 0 {
		i = (i + 1) & mask
	}
	s.tags[i] = tag(h)
	s.places[i].Store(p)
}

const (
	shardBits  = 8
	shardCount = 1 << shardBits
)

// hashMask is for tests: with fewer bits, different values have the same hash.
var hashMask = ^uint64(0)

// split makes a shard and a hash for the index in it out of a hash.
func split(h uint64) (shard uint32, rest uint64) {
	h = value.Mix(0, h) & hashMask
	return uint32(h % shardCount), h >> shardBits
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

// noNumber is what a value gets if there are no numbers left.
const noNumber = ^uint32(0)

// maxNumbers is how many different values a variable can have. Only tests change it.
var maxNumbers = noNumber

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
	if n.vals.n >= maxNumbers {
		n.mu.Unlock()
		return noNumber
	}
	i := n.vals.add(v)
	n.mu.Unlock()
	s.index.add(h, i, func(i uint32) uint64 {
		_, h := split(n.value(i).Hash())
		return h
	})
	return i
}

// find returns the number of a value that has one already.
func (n *numbers) find(v value.Value) (uint32, bool) {
	shard, h := split(v.Hash())
	return n.shards[shard].index.find(h, func(i uint32) bool { return value.Equal(n.value(i), v) })
}

func (n *numbers) value(i uint32) value.Value { return *n.vals.at(i) }

// variables has the numbers of all variables.
type variables []numbers

// find sets row to the numbers of a state, like number, but gives no number to a value. It returns false if there is one without a number.
func (vs variables) find(row []uint32, st, before exec.State, beforeRow []uint32) (ok bool) {
	for i, v := range st {
		if before != nil && v == before[i] {
			row[i] = beforeRow[i]
		} else if row[i], ok = vs[i].find(v); !ok {
			return false
		}
	}
	return true
}

// number sets row to the numbers of a state. before is a state with a known row that most
// values come from. It returns false if there are no numbers left.
func (vs variables) number(row []uint32, st, before exec.State, beforeRow []uint32) bool {
	for i, v := range st {
		if before != nil && v == before[i] {
			row[i] = beforeRow[i]
		} else if row[i] = vs[i].of(v); row[i] == noNumber {
			return false
		}
	}
	return true
}

// values sets the values of some variables from their numbers.
func (vs variables) values(st exec.State, row []uint32, columns []int) {
	for _, v := range columns {
		st[v] = vs[v].value(row[v])
	}
}
