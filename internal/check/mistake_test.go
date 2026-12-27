package check

import (
	"context"
	"errors"
	"fmt"
	"regexp"
	"runtime"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/core"
)

// aPlace is a place in the file with the models. TestPlaces checks places.
var aPlace = regexp.MustCompile(`\S*models\.qnt:\d+:\d+: `)

// outcome returns everything that Run returned as text, but for places.
func outcome(r *Result, err error) string { return aPlace.ReplaceAllString(outcomeOf(r, err), "") }

func outcomeOf(r *Result, err error) string {
	var e *SpecError
	if errors.As(err, &e) {
		return fmt.Sprintf("%v at %v", err, e.Trace.States)
	}
	if err != nil {
		return err.Error()
	}
	return describe(r)
}

// TestMistakes checks what Run makes of a mistake that shows only in some states, and that
// it is the same however the search goes.
func TestMistakes(t *testing.T) {
	for _, c := range []struct {
		model      string
		invariants []string
		want       string
	}{
		// Of the 5 states with this mistake, the first one counts.
		{"step_mistake", nil, "after 0 steps: [QNT503] Division by zero at [[21 0]]"},
		// The invariant is false for 30, before the mistake at 50.
		{"step_mistake", []string{"early"}, "200 states, depth 0, complete false\n2:\n  0: a = 26 b = 0\n    i = 26 0\nafter 0 steps: condition 2: [QNT503] Division by zero at [[50 0]]\n"},
		// The invariant is false for 70, after the mistake at 50.
		{"step_mistake", []string{"late"}, "after 0 steps: condition 2: [QNT503] Division by zero at [[50 0]]"},
		{"step_mistake", []string{"late", "early"}, "200 states, depth 0, complete false\n3:\n  0: a = 26 b = 0\n    i = 26 0\nafter 0 steps: condition 2: [QNT503] Division by zero at [[50 0]]\n"},
		// One invariant is false in the state in which the other one has the mistake.
		{"step_mistake", []string{"late", "same"}, "200 states, depth 0, complete false\n3:\n  0: a = 50 b = 0\n    i = 50 0\nafter 0 steps: condition 2: [QNT503] Division by zero at [[50 0]]\n"},
		// Nothing uses the argument with the mistake.
		{"argument_mistake", nil, "after 2 steps: [QNT503] Division by zero at [[0 0] [0 1] [0 2]]"},
		{"name_mistake", nil, "after 0 steps: [QNT503] Division by zero at [[0]]"},
		{"init_mistake", nil, "after 0 steps: [QNT503] Division by zero at []"},
		{"choice_mistake", nil, "after 0 steps: [QNT503] Division by zero at [[0]]"},
		{"huge_mistake", []string{"holds"}, "20000 states, depth 0, complete true\n"},
		{"nothing_mistake", nil, "the initial action allows no state"},
	} {
		t.Run(fmt.Sprint(c.model, c.invariants), func(t *testing.T) {
			p := load(t, c.model, c.invariants...)
			for i := range 16 {
				o := Options{Invariants: conformance.Conditions(0, len(c.invariants)), Workers: 1 + i%8, noSkip: i%3 == 0}
				if got := outcome(Run(t.Context(), p, o)); got != c.want {
					t.Fatalf("with %+v:\n%s\nwant:\n%s", o, got, c.want)
				}
			}
		})
	}
}

// TestCancel checks that Run ends soon although a single step or property takes forever.
func TestCancel(t *testing.T) {
	for _, name := range []string{"endless_mistake", "endless2_mistake", "endless3_mistake"} {
		t.Run(name, func(t *testing.T) { testCancel(t, load(t, name, "slow")) })
	}
}

func testCancel(t *testing.T, p *core.Program) {
	init, step, slow := p.Conditions[0], p.Conditions[1], p.Conditions[2]
	for i, conditions := range [][]*core.Func{
		{init, step},
		{init, init, slow},
		// As an initial action, it must not read a variable, which this one does not.
		{step, init},
	} {
		p := &core.Program{Vars: p.Vars, Conditions: conditions}
		ctx, cancel := context.WithTimeout(t.Context(), 50*time.Millisecond)
		start := time.Now()
		_, err := Run(ctx, p, Options{Invariants: conformance.Conditions(0, len(conditions)-2)})
		cancel()
		if !errors.Is(err, context.DeadlineExceeded) {
			t.Errorf("%d: got %v", i, err)
		}
		if d := time.Since(start); d > 5*time.Second {
			t.Errorf("%d: it took %v to stop", i, d)
		}
	}
}

// TestLimitInsideLevel checks that a single step that leads to too many states ends soon after MaxStates.
func TestLimitInsideLevel(t *testing.T) {
	r, err := Run(t.Context(), load(t, "many_mistake"), Options{MaxStates: 1000})
	if err != nil {
		t.Fatal(err)
	}
	if r.States <= 1000 || r.States > 1000+runtime.GOMAXPROCS(0) || r.Complete {
		t.Errorf("%d states, complete %v", r.States, r.Complete)
	}
}

// TestCollisions checks that states with the same hash stay different.
func TestCollisions(t *testing.T) {
	defer func(m uint64) { hashMask = m }(hashMask)
	for _, name := range []string{"choices_model", "arguments_model", "ghosts_model", "leases_unchecked_model", "sets_model"} {
		properties := models(t)[name]
		p := load(t, name, properties...)
		o := Options{Observations: conformance.Conditions(0, len(properties))}
		hashMask = ^uint64(0)
		want := outcome(Run(t.Context(), p, o))
		for _, mask := range []uint64{0, 1, 0x700} {
			hashMask = mask
			if got := outcome(Run(t.Context(), p, o)); got != want {
				t.Errorf("%s with the hash mask %x:\n%s\nwant:\n%s", name, mask, got, want)
			}
		}
	}
}
