package check

import (
	"slices"
	"sync"
)

// done remembers for one branch of the step on which values of its variables it ran.
//
// Many variables only record something for the invariants, and no step reads them. States
// that differ in nothing else have the same next states, so the search needs to run the
// branch on one of them only.
type done struct {
	reads  []int
	shards [shardCount]struct {
		mu    sync.Mutex
		index index
		// A row has the numbers of the values, the depth of the state, and its place in
		// the level.
		rows rows[uint32]
	}
}

func newDone(reads []int) *done {
	d := &done{reads: reads}
	for i := range d.shards {
		d.shards[i].rows.columns = len(reads) + 2
	}
	return d
}

// before reports whether the branch need not run on a state, because it runs on an
// earlier one with the same values. In the same level, the first state must run whatever
// the workers do in the meantime, so that the traces are always the same. key is memory
// for this to use.
func (d *done) before(state []uint32, depth, at uint32, key []uint32) bool {
	key = key[:0]
	for _, i := range d.reads {
		key = append(key, state[i])
	}
	n := len(key)
	shard, h := split(hashRow(key))
	sh := &d.shards[shard]
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if i, ok := sh.index.find(h, func(i uint32) bool { return slices.Equal(sh.rows.at(i)[:n], key) }); ok {
		run := sh.rows.at(i)[n:]
		if run[0] < depth || run[1] < at {
			return true
		}
		run[0], run[1] = depth, at
		return false
	}
	i := sh.rows.add(append(key, depth, at))
	sh.index.add(h, i, func(i uint32) uint64 {
		_, h := split(hashRow(sh.rows.at(i)[:n]))
		return h
	})
	return false
}
