package search

import (
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// settle solves a problem with the rule "settle".
func (s *searcher) settle(p problem, notes [][]want) (*temporal.Loop, error) {
	if err := s.show(temporal.Step{Rule: temporal.Settle}); err != nil {
		return nil, err
	}
	next, steady := slices.Clone(p), map[id]id{}
	for i, w := range next {
		if n := &s.list[w.term]; n.temporal && (n.op == temporal.OpOr && w.value || n.op == temporal.OpAnd && !w.value) {
			if to := s.settled(w.term, steady); to != no {
				next[i].term = to
			}
		}
	}
	return s.solve(s.problem(next...), notes)
}

// look finds out what the graph makes sure about all conditions of the property that can decide whether a formula can become steady.
func (s *searcher) look() error {
	if s.lasting != nil {
		return nil
	}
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
	formulas := make([]*temporal.Formula, len(conditions))
	for i, c := range conditions {
		formulas[i] = s.list[c].formula
	}
	all, err := temporal.LastingOf(s.graph, formulas, s.stop)
	if err != nil {
		return err
	}
	s.lasting = make([]temporal.Lasting, s.property)
	for i, c := range conditions {
		s.lasting[c] = all[i]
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
	lasting := func(i id) (l temporal.Lasting) {
		if int(i) < len(s.lasting) {
			l = s.lasting[i]
		}
		return l
	}
	part := func(op temporal.Op, a id) id { return s.build(op, []id{a}) }
	switch {
	case !n.temporal:
		if l := lasting(i); l.NeverComes && l.NeverGoes {
			return part(temporal.OpAlways, part(temporal.OpEventually, i))
		}
	case n.op == temporal.OpAlways:
		if lasting(n.args[0]).NeverComes {
			return part(temporal.OpEventually, i)
		}
	case n.op == temporal.OpEventually:
		if lasting(n.args[0]).NeverGoes {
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
