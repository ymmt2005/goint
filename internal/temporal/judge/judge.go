// Package judge says what a temporal formula means, in simple ways, to check package temporal. Only tests need it.
//
// It follows the first table of docs/temporal.md, and shares only the types with package temporal, and with them Graph.Steps and Set. So a mistake in these could be in both. Holds has the value of a formula for one behavior, and there are three ways to look for a bad one:
//
//   - Bad tries all behaviors up to a length.
//   - Often tries all sets of steps, for a property that only depends on what happens infinitely often. It has no limit on the length.
//   - Exact has no limit either, and is for all formulas that are not too large. It sets a bit for each part of the formula, so it needs Lemmas 2 and 3 of docs/temporal.md, as the code that it judges does.
//
// The package also makes graphs and formulas for such tests, by hand and at random, and damages proofs.
package judge

import (
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// after returns the place after a place.
func after(l temporal.Loop, i int) int {
	if i+1 < len(l.States) {
		return i + 1
	}
	return l.Back
}

// from returns the places from a place on, each of them once.
func from(l temporal.Loop, i int) (places []int) {
	for !slices.Contains(places, i) {
		places = append(places, i)
		i = after(l, i)
	}
	return places
}

// kind returns the kind of the step between two states, or false if there is none.
func kind(g *temporal.Graph, from, to uint32) (uint32, bool) {
	if from == to {
		return g.Stay[from], true
	}
	states, kinds := g.Steps(from)
	i := slices.Index(states, to)
	if i < 0 {
		return 0, false
	}
	return kinds[i], true
}

// Real reports whether the graph has a behavior.
func Real(g *temporal.Graph, l temporal.Loop) bool {
	if len(l.States) == 0 || l.Back < 0 || l.Back >= len(l.States) || !slices.Contains(g.Initial, l.States[0]) {
		return false
	}
	for i, s := range l.States {
		if _, ok := kind(g, s, l.States[after(l, i)]); !ok {
			return false
		}
	}
	return true
}

// Holds reports whether a formula is true at a place of a behavior.
func Holds(g *temporal.Graph, f *temporal.Formula, l temporal.Loop, at int) bool {
	is := func(p *temporal.Formula, at int) bool { return Holds(g, p, l, at) }
	switch f.Op {
	case temporal.OpCond:
		k, _ := kind(g, l.States[at], l.States[after(l, at)])
		return g.True[k].Has(f.Cond)
	case temporal.OpNot:
		return !is(f.Args[0], at)
	case temporal.OpAnd:
		return !slices.ContainsFunc(f.Args, func(p *temporal.Formula) bool { return !is(p, at) })
	case temporal.OpOr:
		return slices.ContainsFunc(f.Args, func(p *temporal.Formula) bool { return is(p, at) })
	case temporal.OpAlways:
		return !slices.ContainsFunc(from(l, at), func(j int) bool { return !is(f.Args[0], j) })
	default:
		return slices.ContainsFunc(from(l, at), func(j int) bool { return is(f.Args[0], j) })
	}
}

// Bad returns a behavior with at most so many states for which a formula is false, if there is one. It tries all of them, the short ones first.
func Bad(g *temporal.Graph, f *temporal.Formula, length int) (bad temporal.Loop, found bool) {
	var paths [][]uint32
	for _, s := range g.Initial {
		paths = append(paths, []uint32{s})
	}
	for n := 1; n <= length; n++ {
		var longer [][]uint32
		for _, p := range paths {
			last := p[len(p)-1]
			for back, s := range p {
				if _, ok := kind(g, last, s); ok && !Holds(g, f, temporal.Loop{States: p, Back: back}, 0) {
					return temporal.Loop{States: p, Back: back}, true
				}
			}
			to, _ := g.Steps(last)
			for s := range uint32(g.Len()) {
				if s == last || slices.Contains(to, s) {
					longer = append(longer, append(slices.Clip(p), s))
				}
			}
		}
		paths = longer
	}
	return temporal.Loop{}, false
}

// Often reports whether a formula is false for some behavior. The formula may have always and eventually only as always(eventually(p)) and eventually(always(p)), with no other
// ones around or in p, and conditions outside of them only about the state. Then its value depends only on the first state and on which steps happen infinitely often. These steps are any set that
// can be reached and in which each step can follow each other one. So this tries all sets, and a graph can have only a few steps.
func Often(g *temporal.Graph, f *temporal.Formula) bool {
	type step struct{ from, to uint32 }
	var steps []step
	for s := range uint32(g.Len()) {
		steps = append(steps, step{s, s})
		to, _ := g.Steps(s)
		for _, t := range to {
			if t != s {
				steps = append(steps, step{s, t})
			}
		}
	}
	// reach returns the states that the steps of a set lead to from a state, and this state.
	reach := func(set uint, from uint32) map[uint32]bool {
		seen := map[uint32]bool{from: true}
		for grows := true; grows; {
			grows = false
			for i, e := range steps {
				if set&(1<<i) != 0 && seen[e.from] && !seen[e.to] {
					seen[e.to], grows = true, true
				}
			}
		}
		return seen
	}
	for set := uint(1); set < 1<<len(steps); set++ {
		connected := true
		var one uint32
		for i, e := range steps {
			if set&(1<<i) != 0 {
				connected = connected && reach(set, e.to)[e.from]
				one = e.from
			}
		}
		for i, e := range steps {
			connected = connected && (set&(1<<i) == 0 || reach(set, one)[e.from])
		}
		if !connected {
			continue
		}
		// some reports whether p is true for a step in the set, and all for each of them.
		value := func(p *temporal.Formula, e step) bool {
			return Holds(g, p, temporal.Loop{States: []uint32{e.from, e.to}}, 0)
		}
		var is func(p *temporal.Formula, first uint32) bool
		is = func(p *temporal.Formula, first uint32) bool {
			switch p.Op {
			case temporal.OpCond:
				return g.True[g.Stay[first]].Has(p.Cond)
			case temporal.OpNot:
				return !is(p.Args[0], first)
			case temporal.OpAnd:
				return !slices.ContainsFunc(p.Args, func(q *temporal.Formula) bool { return !is(q, first) })
			case temporal.OpOr:
				return slices.ContainsFunc(p.Args, func(q *temporal.Formula) bool { return is(q, first) })
			}
			some, all := false, true
			for i, e := range steps {
				if set&(1<<i) != 0 {
					v := value(p.Args[0].Args[0], e)
					some, all = some || v, all && v
				}
			}
			if p.Op == temporal.OpAlways {
				return some
			}
			return all
		}
		for _, first := range g.Initial {
			if reach(1<<len(steps)-1, first)[one] && !is(f, first) {
				return true
			}
		}
	}
	return false
}
