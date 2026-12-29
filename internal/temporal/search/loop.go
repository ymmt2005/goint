package search

import (
	"math"
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// loop returns a short behavior that meets the condition. There are components in which a loop does so. A loop in the nearest one that the search knows is taken, or a state where the behavior stays, if that is shorter.
func (n *nodes) loop() (*temporal.Loop, error) {
	if err := n.stop.Room(4 * len(n.at)); err != nil {
		return nil, err
	}
	n.inside = make([]uint32, len(n.at))
	for i, c := range n.good {
		for _, v := range c.nodes {
			if n.inside[v] == outside {
				n.inside[v] = uint32(i + 1)
			}
		}
	}
	// from has the node before each node plus 1, on a shortest path.
	const first = math.MaxUint32
	from := n.at
	clear(from)
	var queue list[uint32]
	if err := n.starts(func(v uint32) error {
		if from[v] == 0 {
			from[v] = first
			queue.add(v)
		}
		return nil
	}); err != nil {
		return nil, err
	}
	path := func(v uint32) (states []uint32, err error) {
		for ; ; v = from[v] - 1 {
			if states, err = temporal.Append(n.stop, states, v>>n.free); err != nil {
				return nil, err
			}
			if from[v] == first {
				slices.Reverse(states)
				return states, nil
			}
		}
	}
	var best *temporal.Loop
	depth, end := 1, queue.len()
	for i := 0; i < queue.len(); i++ {
		if i == end {
			depth, end = depth+1, queue.len()
		}
		if best != nil && len(best.States) < depth {
			break
		}
		v := *queue.at(i)
		stays, err := n.staysGood(v)
		if err != nil {
			return nil, err
		}
		if stays {
			states, err := path(v)
			if err != nil {
				return nil, err
			}
			best = &temporal.Loop{States: states, Back: len(states) - 1}
			break
		}
		if c := n.inside[v]; c != outside && best == nil {
			around, back, err := n.around(v, c)
			if err != nil {
				return nil, err
			}
			for i := range around {
				around[i] >>= n.free
			}
			states, err := path(v)
			if err != nil {
				return nil, err
			}
			best = &temporal.Loop{Back: depth - 1 + back}
			if best.States, err = temporal.Append(n.stop, states[:depth-1], around...); err != nil {
				return nil, err
			}
			shorten(best)
		}
		if err := n.steps(v, &n.every, func(to, _ uint32) bool {
			if from[to] == 0 {
				from[to] = v + 1
				queue.add(to)
			}
			return true
		}); err != nil {
			return nil, err
		}
	}
	return best, nil
}

// shorten lets the loop begin as early as it can. The behavior stays the same.
func shorten(l *temporal.Loop) {
	for l.Back > 0 && l.States[l.Back-1] == l.States[len(l.States)-1] {
		l.States = l.States[:len(l.States)-1]
		l.Back--
	}
}

// staysGood reports whether a behavior that stays in a node forever meets the condition.
func (n *nodes) staysGood(v uint32) (bool, error) {
	stays, marks := false, temporal.Set(nil)
	err := n.steps(v, &n.every, func(to, rule uint32) bool {
		if to == v {
			stays, marks = true, n.marksOf(rule)
		}
		return !stays && to>>n.free == v>>n.free
	})
	if err != nil || !stays {
		return false, err
	}
	p, err := n.plan(n.root, marks, marks)
	return err == nil && p.value == isTrue, err
}

// around returns the nodes from a node of a component to a loop that meets the condition, and then those of the loop, which begins at the place back.
func (n *nodes) around(entry, number uint32) (path []uint32, back int, err error) {
	c := n.good[number-1]
	for _, v := range c.nodes {
		n.inside[v] = number
	}
	// The loop needs these marks, whatever other marks it has.
	missing, err := n.needed(c.some)
	if err != nil {
		return nil, 0, err
	}
	// The loop starts with the first step that has one of them.
	path, err = n.walk([]uint32{entry}, number, func(_ uint32, m temporal.Set) bool { return missing.IsEmpty() || m.Meets(missing) }, missing)
	if err != nil {
		return nil, 0, err
	}
	back = len(path) - 2
	for !missing.IsEmpty() {
		if path, err = n.walk(path, number, func(_ uint32, m temporal.Set) bool { return m.Meets(missing) }, missing); err != nil {
			return nil, 0, err
		}
	}
	if path[len(path)-1] != path[back] {
		if path, err = n.walk(path, number, func(to uint32, _ temporal.Set) bool { return to == path[back] }, missing); err != nil {
			return nil, 0, err
		}
	}
	return path[:len(path)-1], back, nil
}

// walk adds the nodes after the last one of a path, on a shortest way in a component, up to the first step that is wanted. It takes the marks of this step from missing. The steps before it have none of them.
func (n *nodes) walk(path []uint32, number uint32, wanted func(to uint32, marks temporal.Set) bool, missing temporal.Set) ([]uint32, error) {
	// before is the place of the node before it in the queue.
	type place struct{ node, before uint32 }
	in := n.filter(n.good[number-1].without)
	if err := n.stop.Room(len(n.at) / 8); err != nil {
		return nil, err
	}
	seen := temporal.NewSet(len(n.at))
	var queue list[place]
	add := func(v, before uint32) {
		seen.Add(int(v))
		queue.add(place{v, before})
	}
	add(path[len(path)-1], 0)
	for i := 0; i < queue.len(); i++ {
		found, end := false, uint32(0)
		if err := n.steps(queue.at(i).node, &in, func(to, rule uint32) bool {
			if n.inside[to] != number {
				return true
			}
			if m := n.marksOf(rule); wanted(to, m) {
				missing.RemoveAll(m)
				found, end = true, to
				return false
			}
			if !seen.Has(int(to)) {
				add(to, uint32(i))
			}
			return true
		}); err != nil {
			return nil, err
		}
		if found {
			// This goes back to the first node, which the path has already.
			first, err := len(path), error(nil)
			for i > 0 && err == nil {
				path, err = temporal.Append(n.stop, path, queue.at(i).node)
				i = int(queue.at(i).before)
			}
			if err != nil {
				return nil, err
			}
			slices.Reverse(path[first:])
			return temporal.Append(n.stop, path, end)
		}
	}
	panic("goint: a component has no path between two of its nodes")
}
