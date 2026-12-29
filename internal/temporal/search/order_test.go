package search

import (
	"errors"
	"fmt"
	"math"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// steered returns the assumptions that want different orders of the cases, and goals. Some goals are false.
func steered() (assumptions, goals []about) {
	and, or, not, implies, always, eventually, leadsTo := temporal.And, temporal.Or, temporal.Not, temporal.Implies, temporal.Always, temporal.Eventually, temporal.LeadsTo
	c := func(p, what int) *temporal.Formula { return temporal.Cond(perProcess*p + what) }
	each := func(name string, f func(n, p int) *temporal.Formula) about {
		return about{name: name, of: func(n int) *temporal.Formula {
			return forAll(n, func(p int) *temporal.Formula { return f(n, p) })
		}}
	}
	one := func(name string, f func(n int) *temporal.Formula) about { return about{name: name, of: f} }
	// Each of these needs a bit.
	goesOn := func(n int) *temporal.Formula {
		return forAll(n, func(k int) *temporal.Formula { return leadsTo(c(k, holds), c((k+1)%n, holds)) })
	}
	goesOnAndPasses := func(n int) *temporal.Formula {
		return and(goesOn(n), forAll(n, func(k int) *temporal.Formula { return leadsTo(c(k, holds), c(k, passes)) }))
	}
	assumptions = []about{
		one("all crash or none does", func(n int) *temporal.Formula {
			return or(forAll(n, stays), forAll(n, func(p int) *temporal.Formula { return not(stays(p)) }))
		}),
		each("served if it never crashes", func(n, p int) *temporal.Formula { return implies(stays(p), served(p)) }),
		each("in time or served", func(n, p int) *temporal.Formula { return or(inTime(p), served(p)) }),
		one("the first one crashes or is late", func(n int) *temporal.Formula { return or(not(stays(0)), not(inTime(0))) }),
		one("the token goes on, or the first one crashes", func(n int) *temporal.Formula { return or(and(inTime(0), goesOn(n)), not(stays(0))) }),
		one("the token goes on and passes, or the first one crashes", func(n int) *temporal.Formula { return or(and(inTime(0), goesOnAndPasses(n)), not(stays(0))) }),
		each("at most one crashes", func(n, p int) *temporal.Formula {
			return forAll(p, func(q int) *temporal.Formula { return or(stays(p), stays(q)) })
		}),
		one("all of one half crash", func(n int) *temporal.Formula {
			crash := func(p int) *temporal.Formula { return eventually(c(p, crashed)) }
			return or(forAll(n/2, crash), forAll(n-n/2, func(p int) *temporal.Formula { return crash(n/2 + p) }))
		}),
		each("at most one loses the token for ever", func(n, p int) *temporal.Formula {
			return forAll(p, func(q int) *temporal.Formula { return or(always(not(c(p, holds))), always(not(c(q, holds)))) })
		}),
		one("the token goes on and passes, or each one crashes", func(n int) *temporal.Formula {
			return forAll(3, func(p int) *temporal.Formula { return or(goesOnAndPasses(n), eventually(c(p, crashed))) })
		}),
	}
	goals = []about{
		each("in time if it never crashes", func(n, p int) *temporal.Formula { return implies(stays(p), inTime(p)) }),
		one("the first one gets the token", func(n int) *temporal.Formula { return leadsTo(not(c(0, holds)), c(0, holds)) }),
		each("the first step passes the token on, or it crashes", func(n, p int) *temporal.Formula {
			return or(implies(c(p, holds), eventually(not(c(p, holds)))), eventually(c(p, crashed)))
		}),
		one("the first one loses the token for ever", func(n int) *temporal.Formula { return not(served(0)) }),
	}
	return assumptions, goals
}

// decideIn is Decide with an order, and with a limit for the work. work is the number of questions to stop.
func decideIn(g *temporal.Graph, f *temporal.Formula, o order, most int) (answer string, work int) {
	loop, err := temporal.Decide(g, f, func(int) error {
		if work++; work > most {
			return errEnough
		}
		return nil
	}, func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
		return searchIn(o, g, f, stop, prove)
	})
	switch {
	case errors.Is(err, errEnough):
		return "too much work", work
	case errors.Is(err, temporal.ErrTooLarge):
		return "too large", work
	case err != nil:
		return err.Error(), work
	case loop != nil:
		return "false", work
	}
	return "true", work
}

// TestBetterOrder compares the search with one that is told which cases come first. Nobody can know this in advance, but the search must not need much more work than with the better order, and must have an answer if there is one with either of them.
func TestBetterOrder(t *testing.T) {
	t.Parallel()
	const n, enough = 13, 400
	g := crashRing(n, false)
	assumptions, goals := steered()
	for chosen := range 1 << len(assumptions) {
		var all []*temporal.Formula
		name := ""
		for i, a := range assumptions {
			if chosen>>i&1 == 1 {
				all, name = append(all, a.of(n)), name+a.name+"; "
			}
		}
		if len(all) > 3 {
			continue
		}
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for _, goal := range goals {
				f := temporal.Implies(temporal.And(all...), goal.of(n))
				if compare(t, g, goal.name, f, enough) != "true" || chosen%3 != 0 {
					continue
				}
				// Several goals can have the assumptions for themselves, and then the search has to find the order for each of them.
				compare(t, g, "four times: "+goal.name, forAll(4, func(p int) *temporal.Formula {
					return temporal.And(f, temporal.Eventually(temporal.Cond(perProcess*p+holds)))
				}), enough)
			}
		})
	}
}

// compare returns the answer of the better order, or "" if there is none after so many questions.
func compare(t *testing.T, g *temporal.Graph, name string, f *temporal.Formula, enough int) (best string) {
	least := enough
	for _, o := range []order{settleLast, casesFirst} {
		if a, work := decideIn(g, f, o, least); a == "true" || a == "false" {
			best, least = a, work
		}
	}
	if best == "" {
		return ""
	}
	if a, work := decideIn(g, f, undecided, 8*least+50); a != best {
		t.Errorf("%s: %s after %d questions, and with the better order it is %s after %d", name, a, work, best, least)
	}
	return best
}

// TestFewLargeProblems has a property that falls into some dozens of problems with very many nodes, or into thousands of small ones. With some more bits, the large ones are too large.
func TestFewLargeProblems(t *testing.T) {
	t.Parallel()
	const n, some = 18, 8
	and, or, not, implies := temporal.And, temporal.Or, temporal.Not, temporal.Implies
	c := func(p, what int) *temporal.Formula { return temporal.Cond(perProcess*p + what) }
	each := func(f func(p int) *temporal.Formula) *temporal.Formula {
		return forAll(some, func(p int) *temporal.Formula { return f(p + 1) })
	}
	g := crashRing(n, false)
	for _, bits := range []int{14, 17} {
		assumed := and(
			or(not(stays(0)), not(inTime(0))),
			or(each(stays), each(func(p int) *temporal.Formula { return not(stays(p)) })),
			each(func(p int) *temporal.Formula { return implies(stays(p), served(p)) }),
			each(func(p int) *temporal.Formula { return or(inTime(p), served(p)) }),
			or(and(inTime(0), forAll(bits, func(k int) *temporal.Formula { return temporal.LeadsTo(c(k, holds), c(k+1, holds)) })), not(stays(0))),
		)
		goal := implies(assumed, each(func(p int) *temporal.Formula { return implies(stays(p), inTime(p)) }))
		if a := compare(t, g, fmt.Sprint(bits, " bits"), goal, 10_000); a != "true" {
			t.Errorf("%d bits: %q", bits, a)
		}
	}
}

// TestNextGoal has a goal that is too large for each order, and then one that is false. goint must still come to that.
func TestNextGoal(t *testing.T) {
	t.Parallel()
	const n = 13
	assumptions, goals := steered()
	assumed := temporal.And(assumptions[1].of(n), assumptions[5].of(n), assumptions[7].of(n))
	first := temporal.Implies(assumed, goals[1].of(n))
	g := crashRing(n, false)
	if a, _ := decideIn(g, first, undecided, math.MaxInt); a != "too large" {
		t.Fatalf("the first goal is %s, so this tests nothing", a)
	}
	if a, _ := decideIn(g, temporal.And(first, temporal.Always(temporal.Cond(perProcess*1+holds))), undecided, math.MaxInt); a != "false" {
		t.Errorf("%s, want false", a)
	}
}

// steadyOnly has a property of n processes that is true. All of its cases can become steady, since no process comes back, and the proof takes some work.
func steadyOnly(n int) (*temporal.Graph, *temporal.Formula) {
	return crashRing(n, false), temporal.Implies(temporal.And(forAll(n, func(p int) *temporal.Formula {
		return temporal.Implies(temporal.Always(temporal.Cond(perProcess*p+alive)), temporal.Infinitely(temporal.Cond(perProcess*p+holds)))
	}), forAll(n-1, func(p int) *temporal.Formula {
		return temporal.LeadsTo(temporal.Cond(perProcess*p+holds), temporal.Cond(perProcess*(p+1)+holds))
	})), temporal.LeadsTo(temporal.Cond(holds), temporal.Cond(perProcess*(n-1)+holds)))
}

// TestSettledCostsNothing has a property that has only one problem, but with many nodes, once its formulas are settled. Then the search must not try anything else.
func TestSettledCostsNothing(t *testing.T) {
	t.Parallel()
	g, f := steadyOnly(13)
	want, most := decideIn(g, f, settleLast, math.MaxInt)
	if most < 100 {
		t.Fatalf("this asks only %d times", most)
	}
	if a, work := decideIn(g, f, undecided, math.MaxInt); a != want || work > most+most/10 {
		t.Errorf("%s after %d questions, want %s after %d", a, work, want, most)
	}
}

// TestLookIsLinear checks that the look at the conditions takes 16 times the work for 16 times the conditions. It goes through the kinds of steps once for each word of conditions, and must evaluate only those of the word.
func TestLookIsLinear(t *testing.T) {
	t.Parallel()
	const states = 1 << 14
	asks := func(conditions int) (n int) {
		g := &temporal.Graph{Initial: []uint32{0}}
		for i := range uint32(states) {
			set := temporal.NewSet(conditions)
			set.Add(int(i) % conditions)
			g.True = append(g.True, set)
			judge.Add(g, i, (i+1)%states, i)
		}
		s := &searcher{terms: newTerms(), graph: g, stop: func(int) error { n++; return nil }}
		s.of(forAll(conditions, func(c int) *temporal.Formula { return temporal.Always(temporal.Cond(c)) }))
		s.property = len(s.list)
		if err := s.look(); err != nil {
			t.Fatal(err)
		}
		return n
	}
	few, many := asks(lanes), asks(16*lanes)
	if few < 5 {
		t.Fatalf("this asks only %d times", few)
	}
	if many > 20*few {
		t.Errorf("%d questions for %d conditions, but %d for %d", many, 16*lanes, few, lanes)
	}
}

// TestQuickForgets checks that the quick look leaves no terms behind if it finds nothing. The search after it needs the memory.
func TestQuickForgets(t *testing.T) {
	t.Parallel()
	g, f := steadyOnly(13)
	asked := 0
	s := &searcher{terms: newTerms(), graph: g, stop: func(int) error { asked++; return nil }}
	p := s.problem(want{s.of(f), false})
	s.property = len(s.list)
	if loop, err := s.quick(p); loop != nil || err != nil {
		t.Fatalf("the quick look found %v, %v", loop, err)
	}
	if asked < 50 {
		t.Errorf("the quick look asked only %d times", asked)
	}
	if len(s.list) != s.property {
		t.Errorf("there are %d terms after the quick look, and %d before", len(s.list), s.property)
	}
}
