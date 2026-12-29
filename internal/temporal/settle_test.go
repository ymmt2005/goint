package temporal_test

import (
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// settled returns the steady formula that the checker puts in the place of another one, or nil.
func settled(t *testing.T, g *temporal.Graph, f *temporal.Formula) *temporal.Formula {
	t.Helper()
	out, err := temporal.Settled(g, f)
	if err != nil {
		t.Fatal(err)
	}
	return out
}

// sameMeaning tells for how many parts of a formula there is a steady one, and checks that it has the same value, at each place of all short behaviors that begin anywhere. It needs no search.
func sameMeaning(t *testing.T, s *judge.Steps, f *temporal.Formula) (changed int) {
	t.Helper()
	s.Initial = nil
	for state := range s.Kinds {
		s.Initial = append(s.Initial, uint32(state))
	}
	g := s.Graph()
	if n := settled(t, g, f); n != nil {
		if bad, found := judge.Bad(g, temporal.Always(temporal.Iff(f, n)), 3); found {
			t.Fatalf("%v on %v becomes %v, which is not the same for %v", f, *s, n, bad)
		}
		if n.String() != f.String() {
			changed++
		}
	}
	for _, a := range f.Args {
		changed += sameMeaning(t, s, a)
	}
	return changed
}

// TestSettled is about conditions that never come back, and some that almost never do.
func TestSettled(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(3, 1))
	changed, all := 0, 20_000
	for range all {
		s := judge.RandomSteps(r, 1+r.IntN(4), 20+r.IntN(40))
		s.Settle(r)
		f := judge.RandomCases(r)
		if r.IntN(4) == 0 {
			f = judge.RandomFormula(r, 1+r.IntN(4), false, new([]*temporal.Formula))
		}
		if sameMeaning(t, s, f) > 0 {
			changed++
		}
	}
	t.Logf("%d of %d formulas change", changed, all)
	if changed < all/10 {
		t.Error("these are too few")
	}
}

// TestSettledForms has what becomes of some formulas.
func TestSettledForms(t *testing.T) {
	// The states 0, 1, 2 and 3 come one after the other. These conditions are about the state, but the last one.
	const (
		early = iota // in 0 and 1
		late         // in 2 and 3
		once         // in 2
		yes          // everywhere
		moves        // in each step to another state
	)
	g := &temporal.Graph{Initial: []uint32{0}}
	for s := range uint32(4) {
		set := temporal.NewSet(moves + 1)
		set.Add(yes)
		set.Add([]int{early, early, late, late}[s])
		if s == 2 {
			set.Add(once)
		}
		step := temporal.NewSet(moves + 1)
		step.AddAll(set)
		step.Add(moves)
		g.True = append(g.True, set, step)
		var steps []uint32
		if s < 3 {
			steps = []uint32{s + 1, 2*s + 1}
		}
		judge.Add(g, 2*s, steps...)
	}
	not, and, or, always, eventually, inf := temporal.Not, temporal.And, temporal.Or, temporal.Always, temporal.Eventually, temporal.Infinitely
	c := temporal.Cond
	fair := inf(c(moves))
	goal := eventually(c(once))
	for _, x := range []struct {
		name string
		// If want is nil, there is no steady formula.
		have, want *temporal.Formula
	}{
		{"always, and it never comes back", or(always(c(early)), fair), or(eventually(always(c(early))), fair)},
		{"always, and it comes later", or(always(c(late)), fair), nil},
		{"always, and it comes and goes", or(always(c(once)), fair), nil},
		{"eventually, and it stays", or(eventually(c(late)), fair), or(inf(c(late)), fair)},
		{"eventually, and it goes", or(eventually(c(early)), fair), nil},
		{"eventually, and it comes and goes", or(eventually(c(once)), fair), nil},
		{"it never changes", or(c(yes), fair), or(inf(c(yes)), fair)},
		{"it goes at some time", or(c(early), fair), nil},
		{"it comes at some time", or(c(late), fair), nil},
		{"it is about the step", or(always(c(moves)), fair), nil},
		{"its opposite is about the step", or(eventually(c(moves)), fair), nil},
		{"not always, and it never comes back", or(not(always(c(early))), fair), or(not(eventually(always(c(early)))), fair)},
		{"always not", or(always(not(c(late))), fair), or(not(inf(c(late))), fair)},
		{"a condition of several", or(always(and(c(early), not(c(once)))), fair), or(eventually(always(and(c(early), not(c(once))))), fair)},
		{"an and", and(always(c(early)), fair), and(eventually(always(c(early))), fair)},
		{"with an and in it", or(and(always(c(early)), fair), eventually(c(late))), or(and(eventually(always(c(early))), fair), inf(c(late)))},
		{"one part cannot be steady", or(always(c(early)), fair, goal), nil},
		{"one part of a part cannot be steady", or(always(c(early)), and(fair, goal)), nil},
		{"it is steady already", or(eventually(always(c(early))), fair), or(eventually(always(c(early))), fair)},
		{"it is below another operator", always(or(always(c(early)), c(moves))), nil},
		{"iff", temporal.Iff(always(c(early)), fair), temporal.Iff(eventually(always(c(early))), fair)},
	} {
		if got := settled(t, g, x.have); (got == nil) != (x.want == nil) || got != nil && got.String() != x.want.String() {
			t.Errorf("%s: %v becomes %v, want %v", x.name, x.have, got, x.want)
		}
	}
}

// TestSettledMany has more conditions than a word has bits. Some of them come back.
func TestSettledMany(t *testing.T) {
	const n = 200
	g := &temporal.Graph{Initial: []uint32{0}}
	comesBack := func(i int) bool { return i%67 == 0 }
	for s := range uint32(3) {
		set := temporal.NewSet(n + 1)
		for i := range n {
			if s == 0 || s == 2 && comesBack(i) {
				set.Add(i)
			}
		}
		g.True = append(g.True, set)
		judge.Add(g, s, []uint32{min(s+1, 2), s}...)
	}
	fair := temporal.Infinitely(temporal.Cond(n))
	var back, have, want []*temporal.Formula
	for i := range n {
		up := temporal.Always(temporal.Cond(i))
		if comesBack(i) {
			back = append(back, up)
			continue
		}
		have, want = append(have, temporal.Or(up, fair)), append(want, temporal.Or(temporal.Eventually(up), fair))
	}
	if got, want := settled(t, g, temporal.And(have...)), temporal.And(want...); got == nil || got.String() != want.String() {
		t.Errorf("%v, want: %v", got, want)
	}
	for i := range back {
		// Each of them is at another place.
		if got := settled(t, g, temporal.And(slices.Concat(have[:50*i], back[i:i+1], have[50*i:])...)); got != nil {
			t.Errorf("%v becomes steady: %v", back[i], got)
		}
	}
}

// TestSettledShared has formulas whose parts occur again and again. Written out, they would be too long for any computer.
func TestSettledShared(t *testing.T) {
	s := judge.Steps{Initial: []uint32{0}, Kinds: [][]int{{1, 1}, {-1, 0}}}
	temporalPart, condition := temporal.Always(temporal.Cond(0)), temporal.Cond(0)
	for i := range 100 {
		temporalPart = temporal.Iff(temporalPart, temporal.Infinitely(temporal.Cond(i%4)))
		condition = temporal.Iff(condition, temporal.Not(temporal.And(condition, temporal.Cond(i%4))))
	}
	for _, f := range []*temporal.Formula{temporalPart, temporal.And(temporal.Or(temporal.Always(condition), temporalPart), temporal.Not(temporalPart))} {
		if settled(t, s.Graph(), f) == nil {
			t.Error("there is no formula")
		}
	}
}

// FuzzSettled does the same with the choices of the fuzzing engine.
func FuzzSettled(f *testing.F) {
	r := rand.New(rand.NewPCG(4, 1))
	for range 200 {
		b := make([]byte, 40+r.IntN(80))
		for i := range b {
			b[i] = byte(r.IntN(256))
		}
		f.Add(b)
	}
	f.Fuzz(func(t *testing.T, b []byte) {
		c := (*judge.Bytes)(&b)
		s := judge.RandomSteps(c, 1+c.IntN(4), 40)
		s.Settle(c)
		sameMeaning(t, s, judge.RandomCases(c))
	})
}
