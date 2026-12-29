package search

import (
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// lasting is what the graph makes sure about a condition: that it never becomes true, or never false, after the other. Neither is so if it depends on the step. The checker works this out by itself, so a mistake here gives no wrong answer.
type lasting struct{ neverComes, neverGoes bool }

// settle solves a problem with the rule "settle".
func (s *searcher) settle(p problem, notes [][]want) (*temporal.Loop, error) {
	if err := s.show(temporal.Step{Rule: temporal.Settle}); err != nil {
		return nil, err
	}
	// This is still the same problem.
	s.problems--
	next, steady := slices.Clone(p), map[id]id{}
	for i, w := range next {
		if s.costs(w) {
			if to := s.settled(w.term, steady); to != no {
				next[i].term = to
			}
		}
	}
	return s.solve(s.problem(next...), notes)
}

// costs reports whether a formula of a problem has cases or needs a free bit, or has parts that do.
func (s *searcher) costs(w want) bool {
	switch n := &s.list[w.term]; n.op {
	case temporal.OpOr, temporal.OpEventually:
		return n.temporal && !n.steady && w.value
	case temporal.OpAnd, temporal.OpAlways:
		return n.temporal && !n.steady && !w.value
	}
	return false
}

// look finds out what the graph makes sure about all conditions of the property that can decide whether a formula can become steady.
func (s *searcher) look() error {
	if s.lasting != nil {
		return nil
	}
	// The search needs all of this, and only once. So it is not a part of the budget of an attempt.
	defer func(budget *int) { s.budget = budget }(s.budget)
	s.budget = nil
	var conditions []id
	for _, n := range s.list[:s.property] {
		for _, a := range n.args {
			if n.temporal && !s.list[a].temporal {
				conditions = append(conditions, a)
			}
		}
	}
	slices.Sort(conditions)
	conditions = slices.Compact(conditions)
	if err := s.stop.Room(8 * len(s.graph.True)); err != nil {
		return err
	}
	s.lasting = make([]lasting, s.property)
	// is has the conditions that are true for each kind of step, as bits.
	is := make([]uint64, len(s.graph.True))
	for some := range slices.Chunk(conditions, lanes) {
		e := (&nodes{searcher: s, layout: &layout{}}).evaluator(some)
		for first := 0; first < len(is); first += lanes {
			kinds := make([]uint32, min(lanes, len(is)-first))
			for i := range kinds {
				kinds[i] = uint32(first + i)
			}
			if err := e.load(kinds...); err != nil {
				return err
			}
			if err := e.run(0); err != nil {
				return err
			}
			var b block
			for i, c := range some {
				b[i] = e.of(c)
			}
			b.turn()
			copy(is[first:], b[:len(kinds)])
		}
		// moves has the conditions that depend on the step.
		var comes, goes, moves uint64
		for state := range uint32(s.graph.Len()) {
			here := is[s.graph.Stay[state]]
			to, kinds := s.graph.Steps(state)
			if err := s.tick(1 + len(to)); err != nil {
				return err
			}
			// one has what is true in one of the next states, and all what is true in all of them.
			one, all := here, here
			for i, next := range to {
				there := is[s.graph.Stay[next]]
				one, all = one|there, all&there
				moves |= here ^ is[kinds[i]]
			}
			comes, goes = comes|one&^here, goes|here&^all
		}
		for i, c := range some {
			s.lasting[c] = lasting{neverComes: (comes|moves)>>i&1 == 0, neverGoes: (goes|moves)>>i&1 == 0}
		}
	}
	return nil
}

// settled returns a steady term that has the same value as another one at each place of each behavior, or no if there is none that is easy to find. done has those that it has found.
func (s *searcher) settled(i id, done map[id]id) (to id) {
	if to, ok := done[i]; ok {
		return to
	}
	defer func() { done[i] = to }()
	n := s.list[i]
	if n.steady {
		return i
	}
	// Nothing is known about a condition that is not in the property.
	known := func(i id) (l lasting) {
		if int(i) < len(s.lasting) {
			l = s.lasting[i]
		}
		return l
	}
	part := func(op temporal.Op, a id) id { return s.build(op, []id{a}) }
	switch {
	case !n.temporal:
		if l := known(i); l.neverComes && l.neverGoes {
			return part(temporal.OpAlways, part(temporal.OpEventually, i))
		}
	case n.op == temporal.OpAlways:
		if known(n.args[0]).neverComes {
			return part(temporal.OpEventually, i)
		}
	case n.op == temporal.OpEventually:
		if known(n.args[0]).neverGoes {
			return part(temporal.OpAlways, i)
		}
	default:
		args := make([]id, len(n.args))
		for j, a := range n.args {
			if args[j] = s.settled(a, done); args[j] == no {
				return no
			}
		}
		return s.build(n.op, args)
	}
	return no
}
