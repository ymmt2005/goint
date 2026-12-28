package check

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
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
		// The invariant is false for 67, after the mistake at 50. Both count.
		{"step_mistake", []string{"late"}, "200 states, depth 0, complete false\n2:\n  0: a = 67 b = 0\n    i = 67 0\nafter 0 steps: condition 2: [QNT503] Division by zero at [[50 0]]\n"},
		{"step_mistake", []string{"late", "early"}, "200 states, depth 0, complete false\n2:\n  0: a = 67 b = 0\n    i = 67 0\n3:\n  0: a = 26 b = 0\n    i = 26 0\nafter 0 steps: condition 2: [QNT503] Division by zero at [[50 0]]\n"},
		// One invariant is false in the state in which the other one has the mistake.
		{"step_mistake", []string{"late", "same"}, "200 states, depth 0, complete false\n2:\n  0: a = 67 b = 0\n    i = 67 0\n3:\n  0: a = 50 b = 0\n    i = 50 0\nafter 0 steps: condition 2: [QNT503] Division by zero at [[50 0]]\n"},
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

// mistakenSpec returns a random spec in which some branches of the step run into a mistake in some states. The key in its text says which branch it is.
func mistakenSpec(r *rand.Rand) string {
	const states = 20
	some := func(most int) string {
		var out []string
		for range 1 + r.IntN(most) {
			out = append(out, strconv.Itoa(r.IntN(states)))
		}
		return "Set(" + strings.Join(out, ", ") + ")"
	}
	var step strings.Builder
	for i := range 3 + r.IntN(6) {
		// A branch that reads fewer variables runs on fewer states.
		when, b, c := some(12)+".contains(a)", "0", "0"
		if r.IntN(2) == 0 {
			b = "(b + 1) % 3"
		}
		if r.IntN(2) == 0 {
			c = "(b + c + i) % 3"
			if r.IntN(2) == 0 {
				when += fmt.Sprintf(", c != %d", r.IntN(3))
			}
		}
		to := "i"
		if r.IntN(3) == 0 {
			// The set is small, or most mistakes would be in the first states.
			to, when = fmt.Sprintf("Map(-1 -> 0).get(%d)", 100+i), some(2)+".contains(a)"
		}
		fmt.Fprintf(&step, "    all { %s, nondet i = %s.oneOf() all { a' = %s, b' = %s, c' = %s } },\n", when, some(4), to, b, c)
	}
	var init strings.Builder
	for i := range 1 + r.IntN(3) {
		to := "i"
		if r.IntN(20) == 0 {
			to = fmt.Sprintf("Map(-1 -> 0).get(%d)", 200+i)
		}
		fmt.Fprintf(&init, "    { nondet i = %s.oneOf() all { a' = %s, b' = i %% 2, c' = 0 } },\n", some(2), to)
	}
	return fmt.Sprintf("module main { var a: int var b: int var c: int\n  action init = any {\n%s  }\n  action step = any {\n%s  } }", &init, &step)
}

// TestMistakesOfRandom compares the mistakes that a search runs into with those of the simple search: the first one in the first state that has any.
func TestMistakesOfRandom(t *testing.T) {
	mistakes, first, late := 0, 0, 0
	for seed := range uint64(1000) {
		r := rand.New(rand.NewPCG(seed, 2))
		src := mistakenSpec(r)
		p, err := program(t, src)
		if err != nil {
			t.Fatal(err)
		}
		states, mistake := referenceUntilMistake(t, p)
		want := fmt.Sprintf("%d states", len(states))
		if mistake != nil {
			var way []string
			if len(states) == 0 {
				first++
			} else {
				way = states[len(states)-1].way()
			}
			want = fmt.Sprintf("%s after %v", mistake, way)
			if mistakes++; len(way) > 2 {
				late++
			}
		}
		for i := range 8 {
			o := Options{Workers: 1 + i%5, noSkip: i%4 == 3}
			got := ""
			res, err := Run(t.Context(), p, o)
			if e := (*SpecError)(nil); errors.As(err, &e) {
				var way []string
				for _, state := range e.Trace.States {
					way = append(way, text(state))
				}
				m := (*exec.Mistake)(nil)
				if !errors.As(err, &m) {
					t.Fatalf("seed %d, %+v: %v has no place", seed, o, err)
				}
				got = fmt.Sprintf("%s after %v", m.Err, way)
			} else if err != nil {
				t.Fatal(err)
			} else {
				got = fmt.Sprintf("%d states", res.States)
			}
			if got != want {
				t.Fatalf("seed %d, %+v: got\n%s\nwant\n%s\n%s", seed, o, got, want, src)
			}
		}
	}
	if mistakes < 300 || mistakes > 800 || first < 20 || late < 30 {
		t.Errorf("%d specs have mistakes, %d of them in the initial action, and %d after several steps", mistakes, first, late)
	}
}

// referenceUntilMistake is reference for a spec with mistakes. If there is one, it is in the last state, or in the initial action if there are no states.
func referenceUntilMistake(t *testing.T, p *core.Program) (states []found, mistake error) {
	t.Helper()
	m, err := exec.New(p, exec.Options{Off: exec.All})
	if err != nil {
		t.Fatal(err)
	}
	w := m.Worker(new(atomic.Bool))
	seen := map[string]bool{}
	after := func(action int, before *found, from exec.State) error {
		for _, b := range m.Branches(action) {
			if err := w.Next(b, from, func(s exec.State) {
				if !seen[text(s)] {
					seen[text(s)] = true
					states = append(states, found{slices.Clone(s), before})
				}
			}); err != nil {
				return err
			}
		}
		return nil
	}
	if err := after(Init, nil, nil); err != nil {
		return nil, err
	}
	for i := 0; i < len(states); i++ {
		f := states[i]
		if err := after(Step, &f, f.state); err != nil {
			return states[:i+1], err
		}
	}
	return states, nil
}

// TestMistakeBesideHugeStep has a mistake in one branch, while another one has more next states than anybody can wait for. goint must show the mistake if it
// comes to it, or end at the limit.
func TestMistakeBesideHugeStep(t *testing.T) {
	a := afterMistake
	defer func() { afterMistake = a }()
	afterMistake = 50 * time.Millisecond
	const huge = "nondet i = 100.to(2^62).oneOf() "
	const mistake = "Map(5 -> 1).get(a)"
	for name, src := range map[string]string{
		"limit":                 "var a: int action init = { nondet i = 0.to(1).oneOf() a' = i } action step = any { all { a == 0, " + huge + "a' = i }, all { a == 1, a' = " + mistake + " } }",
		"state after":           "var a: int action init = { nondet i = 0.to(1).oneOf() a' = i } action step = any { all { a == 0, a' = " + mistake + " }, all { a == 1, " + huge + "a' = i } }",
		"many states, or limit": "var a: int action init = { nondet i = 10.to(99).oneOf() a' = i } action step = any { all { a != 50, a < 100, " + huge + "a' = i }, all { a == 50, a' = " + mistake + " } }",
		// The first and the last branch read only a, so they run before the one in between.
		"branch before": "var a: int var b: int action init = all { a' = 0, b' = 0 } action step = any { all { a == 9, a' = 1, b' = 0 }, all { a == b, " + huge +
			"all { a' = i, b' = b } }, all { a == 0, a' = " + mistake + ", b' = 0 } }",
		"branch after": "var a: int var b: int action init = all { a' = 0, b' = 0 } action step = any { all { a == 0, a' = " + mistake + ", b' = 0 }, all { a == b, " + huge +
			"all { a' = i, b' = b } } }",
		"same state": "var a: int action init = a' = 0 action step = any { a' = " + mistake + ", { " + huge + "a' = i + a } }",
		// Such steps lead to nothing, so no limit on states ends them.
		"step to nothing":       "var a: int action init = { nondet i = 0.to(1).oneOf() a' = i } action step = any { all { a == 0, a' = " + mistake + " }, all { a == 1, " + huge + "all { i < 0, a' = i } } }",
		"many steps to nothing": "var a: int action init = { nondet i = 0.to(99).oneOf() a' = i } action step = any { all { a == 0, a' = " + mistake + " }, " + huge + "all { a > 0, i < 0, a' = i } }",
		"slow steps":            "var a: int action init = { nondet i = 0.to(1).oneOf() a' = i } action step = any { all { a == 0, a' = " + mistake + " }, all { a == 1, " + huge + "a' = 1.to(20000).fold(i, (s, x) => (s + x) % 1000) } }",
		"init":                  "var a: int action init = any { a' = 1 / 0, { " + huge + "a' = i } } action step = a' = a",
	} {
		t.Run(name, func(t *testing.T) {
			p, err := program(t, "module main { "+src+" }")
			if err != nil {
				t.Fatal(err)
			}
			for _, o := range []Options{{Workers: 1, MaxStates: 100_000}, {Workers: 4, MaxStates: 100_000}, {Workers: 4, MaxStates: 1000}, {Workers: 1}} {
				if o.MaxStates == 0 && strings.Contains(name, "limit") {
					continue
				}
				ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
				r, err := Run(ctx, p, o)
				cancel()
				m := (*exec.Mistake)(nil)
				if errors.As(err, &m) {
					if name == "limit" {
						t.Errorf("%+v: got %v", o, err)
					}
				} else if err != nil || !strings.Contains(name, "limit") || r.Limit != StatesLimit {
					t.Errorf("%+v: got %+v, error %v", o, r, err)
				}
			}
		})
	}
}

// TestMistakeAfterCut has the clock end at any moment after the first mistake. goint must still show a mistake of the state that it shows, after the fewest steps.
func TestMistakeAfterCut(t *testing.T) {
	a := afterMistake
	defer func() { afterMistake = a }()
	tiny(t)
	n := 0
	for seed := range uint64(300) {
		r := rand.New(rand.NewPCG(seed, 2))
		src := mistakenSpec(r)
		p, err := program(t, src)
		if err != nil {
			t.Fatal(err)
		}
		states, mistake := referenceUntilMistake(t, p)
		if mistake == nil || len(states) == 0 {
			continue
		}
		steps := len(states[len(states)-1].way())
		m, err := exec.New(p, exec.Options{})
		if err != nil {
			t.Fatal(err)
		}
		for i := range 12 {
			afterMistake = time.Duration(i*i) * 500 * time.Nanosecond
			o := Options{Workers: 1 + i%5}
			if i%6 == 5 {
				o.MaxStates = 1 + r.IntN(20)
			}
			res, err := Run(t.Context(), p, o)
			if err == nil && res.Limit == StatesLimit && o.MaxStates > 0 {
				continue
			}
			var e *SpecError
			var shown *exec.Mistake
			if !errors.As(err, &e) || !errors.As(err, &shown) {
				t.Fatalf("seed %d, %+v: got %+v, error %v\n%s", seed, o, res, err, src)
			}
			n++
			if len(e.Trace.States) != steps {
				t.Errorf("seed %d, %+v: %d states, want %d\n%s", seed, o, len(e.Trace.States), steps, src)
			}
			last, w := e.Trace.States[len(e.Trace.States)-1], m.Worker(new(atomic.Bool))
			if !slices.ContainsFunc(m.Branches(Step), func(b *exec.Branch) bool {
				err := w.Next(b, last, func(exec.State) {})
				return err != nil && err.Error() == shown.Err.Error()
			}) {
				t.Errorf("seed %d, %+v: %v is no mistake of the state %v\n%s", seed, o, shown.Err, last, src)
			}
		}
	}
	if n < 1000 {
		t.Errorf("there were only %d mistakes", n)
	}
}

// TestManyMistakes checks that the search ends some time after the first mistake, and not after the last one.
func TestManyMistakes(t *testing.T) {
	a := afterMistake
	defer func() { afterMistake = a }()
	afterMistake = 20 * time.Millisecond
	p, err := program(t, `module main { var a: int
  action init = { nondet i = 0.to(9999).oneOf() a' = i }
  action step = a' = 1 / 1.to(20000).fold(a, (s, x) => (s + x) % 2 * 0) }`)
	if err != nil {
		t.Fatal(err)
	}
	// Without the clock, this takes 10 s or more.
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	if _, err := Run(ctx, p, Options{Workers: 1}); !strings.Contains(fmt.Sprint(err), "[QNT503]") {
		t.Errorf("got %v", err)
	}
}

// TestCancel checks that Run ends soon although a single step or property takes forever.
func TestCancel(t *testing.T) {
	for _, name := range []string{"endless_mistake", "endless2_mistake", "endless3_mistake"} {
		t.Run(name, func(t *testing.T) { testCancel(t, load(t, name, "slow")) })
	}
}

// TestCancelManyChoices has steps with very many ways, but without any large set. Without a look at the clock, the limits and the context between them, each takes several seconds.
func TestCancelManyChoices(t *testing.T) {
	a := afterMistake
	defer func() { afterMistake = a }()
	afterMistake = 50 * time.Millisecond
	many := func(n int, format, between string) string {
		var out []string
		for i := range n {
			out = append(out, fmt.Sprintf(format, i))
		}
		return strings.Join(out, between)
	}
	for _, c := range []struct {
		n int
		// last ends each way.
		last string
	}{{24, "a' = a"}, {31, "a < 0, a' = a"}} {
		any, zero := many(c.n, "any { x%[1]d' = 0, x%[1]d' = 1 }", ", "), many(c.n, "x%d' = 0", ", ")
		head := "module main { var a: int " + many(c.n, "var x%d: int ", "") + " action init = { nondet i = 0.to(1).oneOf() all { a' = i, " + zero + " } }" +
			" action step = any { all { a == 1, " + any + ", " + c.last + " }"
		p, err := program(t, head+" } }")
		if err != nil {
			t.Fatal(err)
		}
		mistaken, err := program(t, head+", all { a == 0, a' = 1 / 0, "+zero+" } } }")
		if err != nil {
			t.Fatal(err)
		}
		for _, workers := range []int{1, 4} {
			for name, want := range map[string]error{"mistake": nil, "context": context.DeadlineExceeded, "limit": nil} {
				if name == "limit" && c.last != "a' = a" {
					// There are no states.
					continue
				}
				p, o, limit := p, Options{Workers: workers}, time.Minute
				switch name {
				case "mistake":
					p = mistaken
				case "context":
					limit = 50 * time.Millisecond
				case "limit":
					o.MaxStates = 1000
				}
				ctx, cancel := context.WithTimeout(t.Context(), limit)
				start := time.Now()
				r, err := Run(ctx, p, o)
				d := time.Since(start)
				cancel()
				if d > 2*time.Second {
					t.Errorf("%s with %q, %d workers: it took %v to stop", name, c.last, workers, d)
				}
				m := (*exec.Mistake)(nil)
				if name == "mistake" && !errors.As(err, &m) || name != "mistake" && !errors.Is(err, want) || name == "limit" && r.Limit != StatesLimit {
					t.Errorf("%s with %q, %d workers: got %+v, error %v", name, c.last, workers, r, err)
				}
			}
		}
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
	if r.States <= 1000 || r.States > 1002+runtime.GOMAXPROCS(0) || r.Complete {
		t.Errorf("%d states, complete %v", r.States, r.Complete)
	}
}

// TestCollisions checks that values with the same hash stay different.
func TestCollisions(t *testing.T) {
	defer func(m uint64) { hashMask = m }(hashMask)
	for _, name := range []string{"choices_model", "arguments_model", "ghosts_model", "leases_unchecked_model", "sets_model"} {
		properties := models(t)[name]
		p := load(t, name, properties...)
		o := Options{Observations: conformance.Conditions(0, len(properties)), traceReached: true}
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
