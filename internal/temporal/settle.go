package temporal

import "math/bits"

// settled returns a formula that has the same value at each place of each behavior of a graph, and for which the rule "either" has fewer cases. In an "or" for which it would make cases, always(c) becomes eventually(always(c)) if the
// graph has no step from a state without c to one with c, and so on. Then the "or" is steady. This is Theorem 5 of docs/temporal.md.
func settled(g *Graph, f *Formula, stop Stop) (*Formula, error) {
	n := &nodes{Checker: &Checker{terms: newTerms(), graph: g, stop: stop}}
	root := n.of(f)
	n.value = make([]bool, len(n.list))
	settling := n.cases(want{root, false})
	// The cases of a single formula cost little.
	if len(settling) < 2 {
		return f, nil
	}
	conditions := n.conditions(settling)
	if len(conditions) == 0 {
		return f, nil
	}
	comes, goes, err := n.changes(conditions)
	if err != nil {
		return nil, err
	}

	// steady has a steady formula for each term that has one, and all has each term with the steady ones in it. The parts of a term come before it.
	steady, all := make([]*Formula, len(n.list)), make([]*Formula, len(n.list))
	changed := false
	for id, t := range n.list {
		all[id] = &Formula{Op: t.op, Cond: t.cond}
		for _, a := range t.args {
			all[id].Args = append(all[id].Args, all[a])
		}
		switch {
		case t.steady:
			steady[id] = all[id]
		case !t.temporal:
			if never(comes, id) && never(goes, id) {
				steady[id] = Infinitely(all[id])
			}
		case t.op == OpAlways:
			if never(comes, t.args[0]) {
				steady[id] = Eventually(all[id])
			}
		case t.op == OpEventually:
			if never(goes, t.args[0]) {
				steady[id] = Always(all[id])
			}
		default:
			s := &Formula{Op: t.op}
			for _, a := range t.args {
				if steady[a] == nil {
					s = nil
					break
				}
				s.Args = append(s.Args, steady[a])
			}
			steady[id] = s
		}
		if settling[id] && steady[id] != nil {
			all[id], changed = steady[id], true
		}
	}
	if !changed {
		return f, nil
	}
	return all[root], nil
}

// never reports whether something never happens to a condition. what has the conditions that somebody asked for.
func never(what map[int]bool, id int) bool {
	happens, asked := what[id]
	return asked && !happens
}

// cases returns the terms for which "either" makes cases if a term should have some value.
func (t *terms) cases(root want) map[int]bool {
	out, seen := map[int]bool{}, map[want]bool{}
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
			out[w.term] = true
		}
		for _, a := range n.args {
			visit(want{a, w.value})
		}
	}
	visit(root)
	return out
}

// conditions returns the terms without temporal operators that decide whether some terms have a steady formula, without those terms for which this cannot be.
func (t *terms) conditions(of map[int]bool) (conditions []int) {
	possible := make([]bool, len(t.list))
	for id, n := range t.list {
		possible[id] = true
		switch {
		case n.steady || !n.temporal:
		case n.isPart():
			possible[id] = !t.list[n.args[0]].temporal
		default:
			for _, a := range n.args {
				possible[id] = possible[id] && possible[a]
			}
		}
	}
	needed, asked := make([]bool, len(t.list)), make([]bool, len(t.list))
	// The parts of a term have lower numbers.
	for id := len(t.list) - 1; id >= 0; id-- {
		n := &t.list[id]
		if !needed[id] && !of[id] || !possible[id] || n.steady {
			continue
		}
		switch {
		case !n.temporal:
			asked[id] = true
		case n.isPart():
			asked[n.args[0]] = true
		default:
			for _, a := range n.args {
				needed[a] = true
			}
		}
	}
	for id, is := range asked {
		if is {
			conditions = append(conditions, id)
		}
	}
	return conditions
}

// changes reports for each condition whether some step leads from a state without it to one with it, or the other way around. If a condition is not about the state, it reports both.
func (n *nodes) changes(conditions []int) (comes, goes map[int]bool, err error) {
	comes, goes = map[int]bool{}, map[int]bool{}
	for len(conditions) > 0 {
		some := conditions[:min(len(conditions), bits.UintSize)]
		conditions = conditions[len(some):]
		class, kinds, err := n.classify(some)
		if err != nil {
			return nil, nil, err
		}
		// is has the conditions that are true for each class, as bits.
		if err := n.stop.Room(8 * len(kinds)); err != nil {
			return nil, nil, err
		}
		is := make([]uint, len(kinds))
		terms := n.below(some, nil)
		for c, kind := range kinds {
			if err := n.tick(1 + len(terms)); err != nil {
				return nil, nil, err
			}
			n.evaluate(terms, kind, 0)
			for i, id := range some {
				if n.value[id] {
					is[c] |= 1 << i
				}
			}
		}
		// differs has those that depend on the step.
		var come, leave, differs uint
		for s := range uint32(n.graph.Len()) {
			here := is[class[n.graph.Stay[s]]]
			to, kinds := n.graph.Steps(s)
			if err := n.tick(1 + len(to)); err != nil {
				return nil, nil, err
			}
			for i, next := range to {
				there := is[class[n.graph.Stay[next]]]
				come |= there &^ here
				leave |= here &^ there
				differs |= here ^ is[class[kinds[i]]]
			}
		}
		for i, id := range some {
			comes[id] = (come|differs)>>i&1 != 0
			goes[id] = (leave|differs)>>i&1 != 0
		}
	}
	return comes, goes, nil
}
