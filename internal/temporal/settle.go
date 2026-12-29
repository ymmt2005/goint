package temporal

import "slices"

// settled returns a formula that has the same value at each place of each behavior of a graph, and for which the rule "either" has fewer cases. In an "or" for which it would make cases, always(c) becomes eventually(always(c)) if the
// graph has no step from a state without c to one with c, and so on. Then the "or" is steady. This is Theorem 5 of docs/temporal.md.
//
// Nobody checks the new formula if there is a proof, so an answer depends on steadily and changes. The rest only chooses where to use the theorem, and a mistake there costs time.
func settled(g *Graph, f *Formula, stop Stop) (*Formula, error) {
	n := &nodes{Checker: &Checker{terms: newTerms(), graph: g, stop: stop}}
	root := n.of(f)
	n.value = make([]bool, len(n.list))
	parts := n.withCases(want{root, false})
	// A single formula gives only as many problems as it has parts.
	if len(parts) < 2 {
		return f, nil
	}
	neverComes, neverGoes, err := n.changes(n.conditions(parts))
	if err != nil {
		return nil, err
	}
	steady, _ := n.steadily(nil, neverComes, neverGoes)
	settles := together(parts, func(id int) bool { return steady[id] != nil })
	if len(settles) == 0 {
		return f, nil
	}
	_, all := n.steadily(settles, neverComes, neverGoes)
	return all[root], nil
}

// steadily returns a steady formula with the same value for each term for which there is one, and each term with the steady formulas of some others in it.
func (t *terms) steadily(settles, neverComes, neverGoes map[int]bool) (steady, all []*Formula) {
	steady, all = make([]*Formula, len(t.list)), make([]*Formula, len(t.list))
	// The parts of a term come before it.
	for id, n := range t.list {
		all[id] = &Formula{Op: n.op, Cond: n.cond}
		s := &Formula{Op: n.op}
		for _, a := range n.args {
			all[id].Args, s.Args = append(all[id].Args, all[a]), append(s.Args, steady[a])
		}
		switch {
		case n.steady:
			steady[id] = all[id]
		case !n.temporal:
			if neverComes[id] && neverGoes[id] {
				steady[id] = Infinitely(all[id])
			}
		case n.op == OpAlways:
			if neverComes[n.args[0]] {
				steady[id] = Eventually(all[id])
			}
		case n.op == OpEventually:
			if neverGoes[n.args[0]] {
				steady[id] = Always(all[id])
			}
		case !slices.Contains(s.Args, nil):
			steady[id] = s
		}
		if settles[id] {
			all[id] = steady[id]
		}
	}
	return steady, all
}

// changes returns the conditions that never come back, since no step leads from a state without them to one with them, and those for which this is so for their "not". A condition that is not about the state is neither.
func (n *nodes) changes(conditions []int) (neverComes, neverGoes map[int]bool, err error) {
	neverComes, neverGoes = map[int]bool{}, map[int]bool{}
	if err := n.stop.Room(8 * len(n.graph.True)); err != nil {
		return nil, nil, err
	}
	// is has the conditions that are true for each kind of step, as bits.
	is := make([]uint64, len(n.graph.True))
	for some := range slices.Chunk(conditions, 64) {
		terms := n.below(some, nil)
		for kind := range is {
			if err := n.tick(1 + len(terms)); err != nil {
				return nil, nil, err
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
		for s := range uint32(n.graph.Len()) {
			here := is[n.graph.Stay[s]]
			to, kinds := n.graph.Steps(s)
			if err := n.tick(1 + len(to)); err != nil {
				return nil, nil, err
			}
			for i, next := range to {
				there := is[n.graph.Stay[next]]
				comes |= there &^ here
				goes |= here &^ there
				differs |= here ^ is[kinds[i]]
			}
		}
		for i, id := range some {
			neverComes[id], neverGoes[id] = (comes|differs)>>i&1 == 0, (goes|differs)>>i&1 == 0
		}
	}
	return neverComes, neverGoes, nil
}

// withCases returns the terms for which "either" makes cases if a term should have some value, and what each of them has to do with the others: the terms in it that are not steady, down to the first ones that are conditions, begin with
// a temporal operator, or have cases of their own.
func (t *terms) withCases(root want) map[int][]int {
	parts, seen := map[int][]int{}, map[want]bool{}
	var visit func(w want)
	visit = func(w want) {
		n := &t.list[w.term]
		if seen[w] || n.steady || !n.temporal || n.isPart() {
			return
		}
		seen[w] = true
		if n.op == OpNot {
			visit(want{n.args[0], !w.value})
			return
		}
		if (n.op == OpOr) == w.value {
			parts[w.term] = nil
		}
		for _, a := range n.args {
			visit(want{a, w.value})
		}
	}
	visit(root)
	for id := range parts {
		seen := map[int]bool{}
		var add func(a int)
		add = func(a int) {
			n := &t.list[a]
			if seen[a] || n.steady {
				return
			}
			seen[a] = true
			if _, cases := parts[a]; cases || !n.temporal || n.isPart() {
				parts[id] = append(parts[id], a)
				return
			}
			for _, a := range n.args {
				add(a)
			}
		}
		for _, a := range t.list[id].args {
			add(a)
		}
	}
	return parts
}

// conditions returns the conditions that decide whether some terms have a steady formula.
func (t *terms) conditions(parts map[int][]int) (conditions []int) {
	for _, of := range parts {
		for _, id := range of {
			if n := &t.list[id]; n.isPart() {
				id = n.args[0]
			}
			if !t.list[id].temporal {
				conditions = append(conditions, id)
			}
		}
	}
	slices.Sort(conditions)
	return slices.Compact(conditions)
}

// together returns the terms that become steady. All of their parts can, and each other term with cases that has one of these parts becomes steady, too. Otherwise, it would help to know this part: if at most one process crashes, there are
// few cases for the processes that crash, and each of them decides all formulas about these.
func together(parts map[int][]int, can func(id int) bool) map[int]bool {
	settles, with := map[int]bool{}, map[int][]int{}
	for id, of := range parts {
		settles[id] = true
		for _, a := range of {
			with[a] = append(with[a], id)
		}
	}
	var stay func(id int)
	stay = func(id int) {
		if !settles[id] {
			return
		}
		delete(settles, id)
		for _, a := range append(slices.Clip(parts[id]), id) {
			others := with[a]
			delete(with, a)
			for _, other := range others {
				stay(other)
			}
		}
	}
	for id, of := range parts {
		if slices.ContainsFunc(of, func(a int) bool { return !can(a) }) {
			stay(id)
		}
	}
	return settles
}
