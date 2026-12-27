package check

import (
	"slices"
	"sync"

	"github.com/ymmt2005/goint/internal/exec"
)

// done remembers on which values of some variables the search ran the branches of the step
// that read these variables and no others.
//
// Many variables only record something for the invariants, and no step reads them. States
// that differ in nothing else have the same next states, so the search needs to run the
// branches on one of them only.
type done struct {
	reads []int
	// branches has the places of the branches in the step.
	branches []int
	store    *store
	shards   [shardCount]struct {
		mu    sync.Mutex
		index index
		// states has a state for each of the values. The store has the values themselves,
		// since copies can need much more memory than the states.
		states list[ref]
		// places has the places in the level of those that belong to it.
		places []uint32
	}
}

// doneOf returns a done for each set of variables that some branches read. There is none for
// all variables, since two states always differ in one of them.
func doneOf(s *store, branches []*exec.Branch) []*done {
	var all []*done
	for i, b := range branches {
		if len(b.Reads) == len(s.vars) {
			continue
		}
		at := slices.IndexFunc(all, func(d *done) bool { return slices.Equal(d.reads, b.Reads) })
		if at < 0 {
			at = len(all)
			all = append(all, &done{reads: b.Reads, store: s})
		}
		all[at].branches = append(all[at].branches, i)
	}
	return all
}

func (d *done) same(key []uint32, state ref) bool {
	l, packed := d.store.packed(state)
	for i, v := range d.reads {
		if l.fields[v].get(packed) != key[i] {
			return false
		}
	}
	return true
}

// before reports whether the branches need not run on a state, because they run on an
// earlier one with the same values. In the same level, the first state must run whatever
// the workers do in the meantime, so that the traces are always the same. row has the
// numbers of the state, and place is that in the level. memory is for this to use.
func (d *done) before(state ref, row []uint32, place uint32, memory []uint32) bool {
	key := memory[:0]
	for _, v := range d.reads {
		key = append(key, row[v])
	}
	shard, h := split(hashRow(key))
	sh := &d.shards[shard]
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if i, ok := sh.index.find(h, func(i uint32) bool { return d.same(key, *sh.states.at(i)) }); ok {
		old := sh.states.n - uint32(len(sh.places))
		if i < old || sh.places[i-old] < place {
			return true
		}
		sh.places[i-old] = place
		return false
	}
	sh.places = append(sh.places, place)
	sh.index.add(h, sh.states.add(state), func(i uint32) uint64 {
		// Nothing needs the key any more.
		key = key[:0]
		l, packed := d.store.packed(*sh.states.at(i))
		for _, v := range d.reads {
			key = append(key, l.fields[v].get(packed))
		}
		_, h := split(hashRow(key))
		return h
	})
	return false
}

// next ends a level.
func (d *done) next() {
	for i := range d.shards {
		d.shards[i].places = d.shards[i].places[:0]
	}
}
