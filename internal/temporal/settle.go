package temporal

import "slices"

// This file has the rule Settle, which is Theorem 5 of docs/temporal.md.

// Lasting says what a graph makes sure about a condition: that no step leads from a state without it to one with it, or that none leads back. Neither is so for a condition that is not about the state.
type Lasting struct{ NeverComes, NeverGoes bool }

// LastingOf returns what a graph makes sure about some conditions.
func LastingOf(g *Graph, conditions []*Formula, stop Stop) ([]Lasting, error) {
	c := &Checker{terms: newTerms(), graph: g, stop: stop}
	ids := make([]int, len(conditions))
	for i, f := range conditions {
		ids[i] = c.of(f)
	}
	return c.learn(ids)
}

// settle returns a problem in which each "or" that should be true, and each "and" that should be false, is steady, if there is a steady formula with the same value at each place. This is point 1.
func (c *Checker) settle(g goal) ([]goal, error) {
	if c.lasting == nil {
		var conditions []int
		for _, n := range c.list[:c.property] {
			for _, a := range n.args {
				if n.temporal && !c.list[a].temporal {
					conditions = append(conditions, a)
				}
			}
		}
		slices.Sort(conditions)
		conditions = slices.Compact(conditions)
		all, err := c.learn(conditions)
		if err != nil {
			return nil, err
		}
		c.lasting = make([]Lasting, c.property)
		for i, id := range conditions {
			c.lasting[id] = all[i]
		}
	}
	next, steady := slices.Clone(g.problem), map[int]int{}
	for i, w := range next {
		if n := c.list[w.term]; n.temporal && (n.op == OpOr && w.value || n.op == OpAnd && !w.value) {
			if to, ok := c.settled(w.term, steady); ok {
				next[i].term = to
			}
		}
	}
	return []goal{{problem: c.flatten(next...), notes: g.notes}}, c.tick(len(next) + len(steady))
}

// settled returns a steady term that has the same value as another one at each place of each behavior, if there is one. done has those that it has found.
func (c *Checker) settled(id int, done map[int]int) (to int, ok bool) {
	if to, ok := done[id]; ok {
		return to, to >= 0
	}
	// Nothing is known about a condition that is not in the property.
	lasting := func(id int) (l Lasting) {
		if id < len(c.lasting) {
			l = c.lasting[id]
		}
		return l
	}
	switch n := c.list[id]; {
	case n.steady:
		to, ok = id, true
	case !n.temporal:
		if l := lasting(id); l.NeverComes && l.NeverGoes {
			to, ok = c.simplified(OpAlways, []int{c.simplified(OpEventually, []int{id})}), true
		}
	case n.op == OpAlways:
		if lasting(n.args[0]).NeverComes {
			to, ok = c.simplified(OpEventually, []int{id}), true
		}
	case n.op == OpEventually:
		if lasting(n.args[0]).NeverGoes {
			to, ok = c.simplified(OpAlways, []int{id}), true
		}
	default:
		var args []int
		ok = true
		for _, a := range n.args {
			if a, ok = c.settled(a, done); !ok {
				break
			}
			args = append(args, a)
		}
		if ok {
			to = c.simplified(n.op, args)
		}
	}
	if !ok {
		to = -1
	}
	done[id] = to
	return to, ok
}

// learn returns what the graph makes sure about some conditions.
func (c *Checker) learn(conditions []int) (all []Lasting, err error) {
	if err := c.stop.Room(8 * len(c.graph.True)); err != nil {
		return nil, err
	}
	n := &nodes{Checker: c, value: make([]bool, len(c.list))}
	// is has the conditions that are true for each kind of step, as bits.
	is := make([]uint64, len(c.graph.True))
	for some := range slices.Chunk(conditions, 64) {
		terms := c.below(some, nil)
		for kind := range is {
			if err := c.tick(1 + len(terms)); err != nil {
				return nil, err
			}
			n.evaluate(terms, uint32(kind), 0)
			is[kind] = 0
			for i, id := range some {
				if n.value[id] {
					is[kind] |= 1 << i
				}
			}
		}
		// differs has those that depend on the step.
		var comes, goes, differs uint64
		for s := range uint32(c.graph.Len()) {
			here := is[c.graph.Stay[s]]
			to, kinds := c.graph.Steps(s)
			if err := c.tick(1 + len(to)); err != nil {
				return nil, err
			}
			for i, next := range to {
				there := is[c.graph.Stay[next]]
				comes |= there &^ here
				goes |= here &^ there
				differs |= here ^ is[kinds[i]]
			}
		}
		for i := range some {
			all = append(all, Lasting{(comes|differs)>>i&1 == 0, (goes|differs)>>i&1 == 0})
		}
	}
	return all, nil
}
