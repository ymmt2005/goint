package search

import (
	"errors"
	"fmt"
	"math"
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// Unfair returns a shortest path from an initial state to a state after which no behavior meets some fairness, or nil if there is no such state. The fairness is made of always(eventually(a)),
// eventually(always(a)), and conditions in a. It has checked that no behavior from there meets it. If it returns nil, nobody has checked this. Each state of the graph must be one to which a path leads.
func Unfair(g *temporal.Graph, fairness *temporal.Formula, stop temporal.Stop) ([]uint32, error) {
	s := &searcher{terms: newTerms(), graph: g, stop: stop}
	p := s.problem(want{s.of(fairness), true})
	for _, w := range p {
		if !s.list[w.term].steady {
			return nil, fmt.Errorf("%v is no fairness", fairness)
		}
	}
	if err := stop.Room(4*g.Len() + g.Len()/8); err != nil {
		return nil, err
	}
	from := make([]uint32, g.Len())
	fine := temporal.NewSet(g.Len())
	if p != nil {
		l := s.layout(p)
		if len(l.parts) > 0 {
			return nil, fmt.Errorf("%v is no fairness", fairness)
		}
		n, err := s.nodes(l)
		if err != nil {
			return nil, err
		}
		n.fair = fine
		if err := n.search(); err != nil {
			return nil, err
		}
		if err := n.spread(n.first, from); err != nil {
			return nil, err
		}
	}

	const first = math.MaxUint32
	clear(from)
	var queue list[uint32]
	for _, v := range g.Initial {
		from[v] = first
		queue.add(v)
	}
	for i := 0; i < queue.len(); i++ {
		v := *queue.at(i)
		if !fine.Has(int(v)) {
			path := []uint32{v}
			var err error
			for ; from[v] != first; v = from[v] - 1 {
				if path, err = temporal.Append(stop, path, from[v]-1); err != nil {
					return nil, err
				}
			}
			slices.Reverse(path)
			// This question has a proof.
			last := *g
			last.Initial = path[len(path)-1:]
			loop, err := Decide(&last, temporal.Not(fairness), stop)
			if err != nil {
				return nil, err
			}
			if loop != nil {
				return nil, errors.New("goint has found a wrong state without fairness. This is a bug of goint")
			}
			return path, nil
		}
		to, _ := g.Steps(v)
		if err := s.tick(1 + len(to)); err != nil {
			return nil, err
		}
		for _, w := range to {
			if from[w] == 0 {
				from[w] = v + 1
				queue.add(w)
			}
		}
	}
	return nil, nil
}

// spread adds to n.fair all states from which a step leads to one in it, and so on. number has the numbers of the components, and no step leads to a higher one. sorted has a place for each state.
func (n *nodes) spread(number, sorted []uint32) error {
	// The states of component c go to the places from start[c-1] on.
	if err := n.stop.Room(4 * len(number)); err != nil {
		return err
	}
	start := make([]uint32, len(number)+1)
	for _, c := range number {
		start[c]++
	}
	for c := 1; c < len(start); c++ {
		start[c] += start[c-1]
	}
	for v, c := range number {
		start[c-1]++
		sorted[start[c-1]-1] = uint32(v)
	}
	for first := 0; first < len(sorted); {
		end, fine := first, false
		for ; end < len(sorted) && number[sorted[end]] == number[sorted[first]]; end++ {
			to, _ := n.graph.Steps(sorted[end])
			if err := n.tick(1 + len(to)); err != nil {
				return err
			}
			fine = fine || n.fair.Has(int(sorted[end])) || slices.ContainsFunc(to, func(w uint32) bool { return n.fair.Has(int(w)) })
		}
		if fine {
			for _, v := range sorted[first:end] {
				n.fair.Add(int(v))
			}
		}
		first = end
	}
	return nil
}
