package search

import (
	"math/rand/v2"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// largeGraph is a graph as specs have it: most steps go on, and some go back a little. Condition 1 is that a state waits, 2 that it has an answer, 3 that an action is possible, and 4 that a step takes it.
func largeGraph(states int) *temporal.Graph {
	r := rand.New(rand.NewPCG(1, 2))
	g := &temporal.Graph{Initial: []uint32{0, 1}, True: judge.Kinds(5)}
	for s := range states {
		// The action is always possible, and each other step answers.
		about := uint32(1<<3 | r.IntN(2)<<1 | r.IntN(8)/7<<2)
		var steps []uint32
		for range 1 + r.IntN(6) {
			to := min(states-1, s+1+r.IntN(20))
			kind := about | 1<<4
			if r.IntN(4) == 0 {
				to, kind = max(0, s-r.IntN(50)), about
			}
			if to != s {
				steps = append(steps, uint32(to), kind)
			}
		}
		judge.Add(g, about, steps...)
	}
	return g
}

func BenchmarkSearch(b *testing.B) {
	g := largeGraph(1_000_000)
	waits, answers, can, takes := temporal.Cond(1), temporal.Cond(2), temporal.Cond(3), temporal.Cond(4)
	fair := temporal.WeakFair(can, takes)
	for name, f := range map[string]*temporal.Formula{
		"always":     temporal.Always(can),
		"infinitely": temporal.Implies(fair, temporal.Infinitely(takes)),
		"leadsTo":    temporal.Implies(fair, temporal.LeadsTo(waits, takes)),
		"violated":   temporal.Implies(fair, temporal.LeadsTo(waits, answers)),
		"strong":     temporal.Implies(temporal.And(fair, temporal.StrongFair(waits, answers)), temporal.LeadsTo(waits, answers)),
		"unfair":     temporal.LeadsTo(waits, answers),
	} {
		b.Run(name, func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, _, err := find(g, f); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(name+"/check", func(b *testing.B) {
			_, proof, err := find(g, f)
			if err != nil {
				b.Fatal(err)
			}
			if proof == nil {
				b.Skip("there is a violation")
			}
			b.ReportAllocs()
			for b.Loop() {
				if err := check(g, f, proof); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
