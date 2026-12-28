package judge

import (
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// Exact reports whether a formula is false for some behavior, however long it is. ok is false if this is too much for it. Conditions outside of always and eventually must be only about the state.
//
// It is the method of docs/temporal.md without all that makes it fast: there is a bit for every always and eventually, and no rule for cases. A behavior is then a path through states with bits, which keeps the
// rules for a step, and which makes true again and again what each bit promises.
func Exact(g *temporal.Graph, f *temporal.Formula) (bad, ok bool) {
	const maxNodes = 1000
	var parts []*temporal.Formula
	bit := map[*temporal.Formula]int{}
	names := map[string]int{}
	var visit func(f *temporal.Formula)
	visit = func(f *temporal.Formula) {
		for _, a := range f.Args {
			visit(a)
		}
		if f.Op == temporal.OpAlways || f.Op == temporal.OpEventually {
			i, seen := names[f.String()]
			if !seen {
				i = len(parts)
				names[f.String()], parts = i, append(parts, f)
			}
			bit[f] = i
		}
	}
	visit(f)
	if len(parts) > 10 || g.Len()<<len(parts) > maxNodes {
		return false, false
	}
	// is returns the value of a formula at a place, by the kind of the step from there and the bits.
	var is func(f *temporal.Formula, kind uint32, bits int) bool
	is = func(f *temporal.Formula, kind uint32, bits int) bool {
		switch f.Op {
		case temporal.OpCond:
			return g.True[kind].Has(f.Cond)
		case temporal.OpNot:
			return !is(f.Args[0], kind, bits)
		case temporal.OpAnd:
			return !slices.ContainsFunc(f.Args, func(a *temporal.Formula) bool { return !is(a, kind, bits) })
		case temporal.OpOr:
			return slices.ContainsFunc(f.Args, func(a *temporal.Formula) bool { return is(a, kind, bits) })
		}
		return bits>>bit[f]&1 != 0
	}
	type step struct {
		to int
		// kept has the parts that this step does not leave open: an eventually that is true now, and not only later, or an always that is false now.
		kept int
	}
	all := 1<<len(parts) - 1
	next := make([][]step, g.Len()<<len(parts))
	for s := range uint32(g.Len()) {
		states, kinds := g.Steps(s)
		states, kinds = append([]uint32{s}, states...), append([]uint32{g.Stay[s]}, kinds...)
		for i, to := range states {
			for now := 0; now <= all; now++ {
				kept := 0
				// An always is true if it is now and later, and an eventually if it is now or later. later can have any value for the bits in either.
				later, either, possible := 0, 0, true
				for j, p := range parts {
					value, b, one := is(p.Args[0], kinds[i], now), now>>j&1 != 0, 1<<j
					decides := value == (p.Op == temporal.OpEventually)
					switch {
					case decides && b != value:
						possible = false
					case decides:
						either |= one
					case b:
						later |= one
					}
					if decides || b == (p.Op == temporal.OpAlways) {
						kept |= one
					}
				}
				for bits := 0; possible && bits <= all; bits++ {
					if bits&^either == later {
						from := int(s)<<len(parts) | now
						next[from] = append(next[from], step{int(to)<<len(parts) | bits, kept})
					}
				}
			}
		}
	}
	reach := make([][]bool, len(next))
	for v := range next {
		reach[v] = make([]bool, len(next))
		reach[v][v] = true
		for queue := []int{v}; len(queue) > 0; queue = queue[1:] {
			for _, e := range next[queue[0]] {
				if !reach[v][e.to] {
					reach[v][e.to], queue = true, append(queue, e.to)
				}
			}
		}
	}
	// lasts reports whether a path can go through a node again and again, and leave nothing open.
	lasts := func(v int) bool {
		kept, any := 0, false
		for w := range next {
			for _, e := range next[w] {
				if reach[v][w] && reach[e.to][v] {
					kept, any = kept|e.kept, true
				}
			}
		}
		return any && kept == all
	}
	good := make([]bool, len(next))
	for v := range good {
		good[v] = lasts(v)
	}
	for _, s := range g.Initial {
		for bits := 0; bits <= all; bits++ {
			if is(f, g.Stay[s], bits) {
				continue
			}
			for v, r := range reach[int(s)<<len(parts)|bits] {
				if r && good[v] {
					return true, true
				}
			}
		}
	}
	return false, true
}
