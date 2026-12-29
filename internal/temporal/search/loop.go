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
	var queue []uint32
	if err := n.starts(func(v uint32) error {
		if from[v] == 0 {
			from[v], queue = first, append(queue, v)
		}
		return nil
	}); err != nil {
		return nil, err
	}
	path := func(v uint32) (states []uint32) {
		for ; ; v = from[v] - 1 {
			states = append(states, v>>n.free)
			if from[v] == first {
				slices.Reverse(states)
				return states
			}
		}
	}
	var best *temporal.Loop
	depth, end := 1, len(queue)
	for i := 0; i < len(queue); i++ {
		if i == end {
			depth, end = depth+1, len(queue)
		}
		if best != nil && len(best.States) < depth {
			break
		}
		v := queue[i]
		stays, err := n.staysGood(v)
		if err != nil {
			return nil, err
		}
		if stays {
			states := path(v)
			best = &temporal.Loop{States: states, Back: len(states) - 1}
			break
		}
		if c := n.inside[v]; c != outside && best == nil {
			before, around, err := n.around(v, c)
			if err != nil {
				return nil, err
			}
			best = &temporal.Loop{States: path(v)}
			best.States = best.States[:depth-1]
			for _, w := range before {
				best.States = append(best.States, w>>n.free)
			}
			best.Back = len(best.States)
			for _, w := range around {
				best.States = append(best.States, w>>n.free)
			}
			shorten(best)
		}
		if err := n.steps(v, &n.every, func(to, _ uint32) bool {
			if from[to] == 0 {
				from[to], queue = v+1, append(queue, to)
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

// around returns a loop in a component that meets the condition, and the nodes from a node to its start.
func (n *nodes) around(entry, number uint32) (before, loop []uint32, err error) {
	c := n.good[number-1]
	for _, v := range c.nodes {
		n.inside[v] = number
	}
	// The loop needs these marks, whatever other marks it has.
	missing, err := n.needed(c.some)
	if err != nil {
		return nil, nil, err
	}
	// The loop starts with the first step that has one of them.
	walk, err := n.walk(entry, number, func(_ uint32, m temporal.Set) bool { return missing.IsEmpty() || m.Meets(missing) }, missing)
	if err != nil {
		return nil, nil, err
	}
	walk = append([]uint32{entry}, walk...)
	before, loop = walk[:len(walk)-2], walk[len(walk)-2:]
	for !missing.IsEmpty() {
		more, err := n.walk(loop[len(loop)-1], number, func(_ uint32, m temporal.Set) bool { return m.Meets(missing) }, missing)
		if err != nil {
			return nil, nil, err
		}
		loop = append(loop, more...)
	}
	if loop[len(loop)-1] != loop[0] {
		more, err := n.walk(loop[len(loop)-1], number, func(to uint32, _ temporal.Set) bool { return to == loop[0] }, missing)
		if err != nil {
			return nil, nil, err
		}
		loop = append(loop, more...)
	}
	return before, loop[:len(loop)-1], nil
}

// walk returns the nodes after a node on a shortest path in a component, up to the first step that is wanted. It takes the marks of this step from missing. The steps before it have none of them.
func (n *nodes) walk(start, number uint32, wanted func(to uint32, marks temporal.Set) bool, missing temporal.Set) ([]uint32, error) {
	// before is the place of the node before it in the queue.
	type place struct{ node, before uint32 }
	in := n.filter(n.good[number-1].without)
	seen := temporal.NewSet(len(n.at))
	seen.Add(int(start))
	queue := []place{{node: start}}
	for i := 0; i < len(queue); i++ {
		var walk []uint32
		if err := n.steps(queue[i].node, &in, func(to, rule uint32) bool {
			if n.inside[to] != number {
				return true
			}
			if m := n.marksOf(rule); wanted(to, m) {
				missing.RemoveAll(m)
				walk = append(walk, to)
				for at := queue[i]; at.node != start; at = queue[at.before] {
					walk = append(walk, at.node)
				}
				return false
			}
			if !seen.Has(int(to)) {
				seen.Add(int(to))
				queue = append(queue, place{to, uint32(i)})
			}
			return true
		}); err != nil {
			return nil, err
		}
		if walk != nil {
			slices.Reverse(walk)
			return walk, nil
		}
	}
	panic("goint: a component has no path between two of its nodes")
}
