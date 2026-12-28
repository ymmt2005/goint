package judge

import (
	"math/rand/v2"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
)

// TestHolds has the value of each operator on behaviors that are worked out by hand.
func TestHolds(t *testing.T) {
	// The states are 0, 1 and 2 in a ring. Condition 0 is "in state 1", condition 1 is "in state 2", and condition 2 is "this step moves".
	g := (&Steps{[]uint32{0}, [][]int{{0, 4, -1}, {-1, 1, 5}, {6, -1, 2}}}).Graph()
	one, two, moves := temporal.Cond(0), temporal.Cond(1), temporal.Cond(2)
	ring := temporal.Loop{States: []uint32{0, 1, 2}, Back: 0}
	stop := temporal.Loop{States: []uint32{0, 1, 2}, Back: 2}
	for _, c := range []struct {
		f          *temporal.Formula
		ring, stop bool
	}{
		{temporal.True, true, true},
		{temporal.False, false, false},
		{one, false, false},
		{temporal.Not(one), true, true},
		{moves, true, true},
		{temporal.Eventually(one), true, true},
		{temporal.Always(one), false, false},
		{temporal.Always(moves), true, false},
		{temporal.Infinitely(one), true, false},
		{temporal.Infinitely(two), true, true},
		{temporal.Eventually(temporal.Always(two)), false, true},
		{temporal.Eventually(temporal.Always(moves)), true, false},
		{temporal.LeadsTo(two, one), true, false},
		{temporal.LeadsTo(one, two), true, true},
		{temporal.Eventually(temporal.And(two, temporal.Eventually(one))), true, false},
		{temporal.Eventually(temporal.And(one, moves)), true, true},
		{temporal.Eventually(temporal.And(two, temporal.Not(moves))), false, true},
		{temporal.Implies(moves, one), false, false},
		{temporal.Iff(temporal.Infinitely(one), temporal.Always(moves)), true, true},
		{temporal.Iff(temporal.Infinitely(one), temporal.Infinitely(two)), true, false},
		{temporal.IfElse(moves, temporal.Eventually(two), one), true, true},
		{temporal.WeakFair(temporal.Not(one), moves), true, false},
		{temporal.WeakFair(one, moves), true, true},
		{temporal.StrongFair(two, one), true, false},
		{temporal.StrongFair(one, moves), true, true},
	} {
		if got := Holds(g, c.f, ring, 0); got != c.ring {
			t.Errorf("%v on the ring is %t", c.f, got)
		}
		if got := Holds(g, c.f, stop, 0); got != c.stop {
			t.Errorf("%v on the behavior that stops is %t", c.f, got)
		}
	}
	for _, l := range []temporal.Loop{{}, {States: []uint32{1}, Back: 0}, {States: []uint32{0, 2}, Back: 1}, {States: []uint32{0, 1}, Back: 0}, {States: []uint32{0}, Back: 1}, {States: []uint32{0}, Back: -1}} {
		if Real(g, l) {
			t.Errorf("%v is no behavior", l)
		}
	}
	if !Real(g, ring) || !Real(g, stop) {
		t.Error("the ring and the behavior that stops are behaviors")
	}
}

// TestBadOften compares the two ways to find a behavior, on all formulas that both can decide.
func TestBadOften(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	count := map[bool]int{}
	for range 3000 {
		steps := RandomSteps(r, 1+r.IntN(3), 50)
		g, f := steps.Graph(), RandomOften(r, 2)
		// A connected set of the at most nine steps can need a long loop. With three states, a loop through all the states and steps that matter has at most this length in nearly every case, and the
		// reverse is always exact.
		l, bad := Bad(g, f, 7)
		often := Often(g, f)
		count[often]++
		if exact, ok := Exact(g, f); ok && exact != often {
			t.Fatalf("%v on %v: Exact says %t, and trying all sets of steps %t", f, *steps, exact, often)
		}
		if bad != often {
			t.Fatalf("%v on %v: trying all behaviors says %t %v, and trying all sets of steps %t", f, *steps, bad, l, often)
		}
		if bad && (!Real(g, l) || Holds(g, f, l, 0)) {
			t.Fatalf("%v on %v: %v is no behavior for which it is false", f, *steps, l)
		}
	}
	if count[true] < 500 || count[false] < 500 {
		t.Errorf("too few different answers: %v", count)
	}
}

// TestExact compares Exact with trying all short behaviors. TestBadOften compares it with Often.
func TestExact(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 1))
	count := map[bool]int{}
	missed := 0
	for range 6000 {
		s := RandomSteps(r, 1+r.IntN(3), 50)
		g, f := s.Graph(), RandomFormula(r, 1+r.IntN(4), false, new([]*temporal.Formula))
		exact, ok := Exact(g, f)
		if !ok {
			continue
		}
		count[exact]++
		switch l, bad := Bad(g, f, 5); {
		case bad && !exact:
			t.Fatalf("%v on %v is false for %v", f, s, l)
		case exact && !bad:
			// Some need a longer behavior.
			missed++
			if _, bad := Bad(g, f, 8); !bad {
				t.Errorf("%v on %v should be false for some behavior", f, s)
			}
		}
	}
	t.Logf("%v, and %d need more than five states", count, missed)
	if count[true] < 1000 || count[false] < 1000 {
		t.Errorf("too few different answers: %v", count)
	}
}
