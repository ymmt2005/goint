package temporal_test

import (
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// usedKinds returns the graph without the kinds that no step has. goint makes no others.
func usedKinds(g *temporal.Graph) *temporal.Graph {
	out := *g
	out.True = nil
	numbers := map[uint32]uint32{}
	of := func(kinds []uint32) (all []uint32) {
		for _, k := range kinds {
			n, ok := numbers[k]
			if !ok {
				n = uint32(len(out.True))
				numbers[k], out.True = n, append(out.True, g.True[k])
			}
			all = append(all, n)
		}
		return all
	}
	out.Stay, out.Kinds = of(g.Stay), nil
	for _, kinds := range g.Kinds {
		out.Kinds = append(out.Kinds, of(kinds))
	}
	return &out
}

func TestMergeConditions(t *testing.T) {
	// Conditions 0 and 64 are never true, 1 and 65 always, 2 and 66 are the same, and 3 and 67 differ from them, and from each other, in one kind only.
	g := &temporal.Graph{}
	for k := range 70 {
		set := temporal.NewSet(68)
		for c, value := range map[int]bool{1: true, 2: k%2 == 0, 3: k%2 == 0 || k == 69} {
			if value {
				set.Add(c)
				set.Add(c + 64)
			}
		}
		if k == 67 {
			set.Add(67)
		}
		g.True = append(g.True, set)
	}
	merge, err := temporal.MergeConditions(g, 68, never)
	if err != nil {
		t.Fatal(err)
	}
	c := temporal.Cond
	f := temporal.And(c(0), temporal.Not(c(64)), temporal.Or(c(1), c(65)), temporal.Always(c(2)), temporal.Eventually(c(66)), c(3), c(67))
	if got, want := merge(f).String(), "and(or(), not(or()), or(and(), and()), always(c2), eventually(c2), c3, c67)"; got != want {
		t.Errorf("%v becomes %s, not %s", f, got, want)
	}
	shared := temporal.Always(c(2))
	if two := merge(temporal.And(shared, temporal.Not(shared))); two.Args[0] != two.Args[1].Args[0] {
		t.Error("a part in two places is written twice")
	}
}

// TestMergedMeaning checks that a property has the same answer after MergeConditions.
func TestMergedMeaning(t *testing.T) {
	r := rand.New(rand.NewPCG(21, 0))
	count := map[bool]int{}
	for range 20000 {
		s, f := judge.Small(r)
		g := usedKinds(s.Graph())
		merge, err := temporal.MergeConditions(g, judge.Conditions, never)
		if err != nil {
			t.Fatal(err)
		}
		merged := merge(f)
		if merged.String() == f.String() {
			continue
		}
		before, ok1 := judge.Exact(g, f)
		after, ok2 := judge.Exact(g, merged)
		if !ok1 || !ok2 {
			continue
		}
		if before != after {
			t.Fatalf("%v on %v becomes %v, with another answer", f, *s, merged)
		}
		count[before]++
	}
	t.Log(count)
	if slices.Min([]int{count[true], count[false]}) < 1000 {
		t.Errorf("too few: %v", count)
	}
}
