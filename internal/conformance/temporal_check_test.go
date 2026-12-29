package conformance

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/reference"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// decide returns what goint says about a temporal property. The reference must agree that a counterexample is a behavior for which the property is false.
func decide(ctx context.Context, p *resolve.Program, main *resolve.Module, step, property string) (string, error) {
	program, err := compile.Temporal(p, main, []string{"init", step}, nil, []string{property})
	if err != nil {
		return "", err
	}
	r, err := check.Run(ctx, program, check.Options{Temporal: []int{2}, Workers: 2})
	if err != nil {
		return "", err
	}
	if !r.Complete {
		return "", fmt.Errorf("the search is not complete")
	}
	answer := r.Temporal[2]
	if answer.Mistake != nil {
		return "", answer.Mistake
	}
	if answer.Violated == nil {
		return Holds, nil
	}
	s, err := meaning(p, main, "init", step, property)
	if err != nil {
		return "", err
	}
	return Violated, breaks(s, answer.Violated)
}

// breaks returns an error if a trace is no behavior, or does not break the property, which is the condition 2.
func breaks(s *reference.Spec, t *check.Trace) error {
	text := func(names []string, values func(i int) value.Value) string {
		var vars []string
		for i, name := range names {
			// The names of the reference begin with the place of the declaration, and not with the instance.
			vars = append(vars, fmt.Sprintf("%s = %v", name[strings.LastIndexAny(name, " :")+1:], values(i)))
		}
		slices.Sort(vars)
		return strings.Join(vars, "; ")
	}
	of := func(state reference.State) string {
		names := slices.Collect(maps.Keys(state))
		return text(names, func(i int) value.Value { return state[names[i]] })
	}
	// follow returns the state of the reference after another one. A step in which nothing happens has no events.
	follow := func(from reference.State, values []value.Value, happens bool) (reference.State, error) {
		to := text(t.Vars, func(i int) value.Value { return values[i] })
		condition := 1
		if from == nil {
			condition = 0
		}
		next, err := s.Next(condition, from)
		if err != nil {
			return nil, err
		}
		i := slices.IndexFunc(next, func(n reference.State) bool { return of(n) == to })
		switch {
		case i >= 0 && happens:
			return next[i], nil
		case i < 0 && !happens && from != nil && of(from) == to:
			return from, nil
		}
		return nil, fmt.Errorf("%v leads to %v, and the trace says %t for %s", from, next, happens, to)
	}
	path := reference.Path{Back: t.Loop.Back}
	var at reference.State
	var err error
	for i, values := range t.States {
		if at, err = follow(at, values, t.Steps[i] != nil); err != nil {
			return err
		}
		path.States = append(path.States, at)
	}
	if _, err := follow(at, t.States[t.Loop.Back], t.Loop.Step != nil); err != nil {
		return err
	}
	if holds, err := s.Holds(2, path); err != nil || holds {
		return fmt.Errorf("the property holds for the counterexample %v: %w", path, err)
	}
	return nil
}

// temporalDifferences are the questions for which goint does not say what TLC says, with its answer or a part of the reason why it refuses the property.
var temporalDifferences = map[string]string{
	// A name stands for its expression, also if that is a temporal formula. TLC cannot handle it in these places.
	"temporal.qnt counter p_temporal_arguments": Holds,
	"temporal.qnt counter p_iff":                Violated,
	// TLC only accepts one form of each formula with an action in it. This one means the same.
	"temporal.qnt counter p_change_once": Holds,

	"temporal.qnt swap p_set":                        "a tuple of variables. A set does not change",
	"temporal.qnt swap p_keep_set":                   "a tuple of variables. A set does not change",
	"temporal.qnt counter p_expression":              "a variable or a tuple of variables",
	"temporal.qnt counter p_enabled_in_fair_action":  "enabled is only possible in a condition",
	"temporal.qnt swap p_mistake_open_variable":      "must say what the next value of y is",
	"temporal.qnt swap p_enabled_though_never_taken": "no temporal operator",
	"temporal.qnt counter p_first_state":             "no temporal operator",
	"temporal.qnt counter p_first_state_false":       "no temporal operator",
	"ewd426.qnt broken_ewd426 convergence":           "the assumption",
	"ewd426.qnt broken_ewd426 closure":               "the assumption",
	"ewd426.qnt broken_ewd426 persistence":           "the assumption",
}

// TestTemporal compares goint with TLC on the questions about temporal properties.
func TestTemporal(t *testing.T) {
	var want Temporal
	readJSON(t, "testdata/temporal.want.json", &want)
	calls, err := TemporalCalls(".")
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range calls {
		tlc := want.Answers[c.String()]
		t.Run(c.String(), func(t *testing.T) {
			t.Parallel()
			p := load(t, c.File)
			main, err := p.Main(c.Main)
			if err != nil {
				t.Fatal(err)
			}
			step := c.Step
			if step == "" {
				step = "step"
			}
			got, err := decide(t.Context(), p, main, step, c.Property)
			difference, differs := temporalDifferences[c.String()]
			switch {
			case differs && got == "" && err != nil && strings.Contains(err.Error(), difference):
			case differs && err == nil && got == difference && got != tlc:
			case !differs && got == "" && err != nil && strings.Contains(err.Error(), "[QNT200]") && strings.HasPrefix(tlc, Refused):
			case !differs && errors.As(err, new(*exec.Mistake)) && tlc == Fails:
			case !differs && err == nil && got == tlc:
			default:
				t.Errorf("goint says %s: %v, and TLC %s", got, err, tlc)
			}
		})
	}
}

// randomTemporal compares goint with the reference on random temporal properties, and with TLC if want is there.
func randomTemporal(t *testing.T, spec *specgen.Temporal, want []string) (compared int) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": spec.Text(spec.Names...)})
	if err != nil {
		t.Fatal(err)
	}
	var b *behaviors
	for i, name := range spec.Names {
		got, err := decide(t.Context(), p, main, "step", name)
		if err != nil && strings.Contains(err.Error(), "no temporal operator") {
			// TLC has an answer for the first state.
			continue
		}
		if err != nil {
			t.Errorf("%s: %s: %v\n%s", name, got, err, spec.Text(name))
			continue
		}
		compared++
		if want != nil && want[i] != Refused {
			if got != want[i] {
				t.Errorf("%s: goint gives %s, and TLC %s\n%s", name, got, want[i], spec.Text(name))
			}
			continue
		}
		if got == Violated {
			// The reference has seen the counterexample.
			continue
		}
		if b == nil {
			s, err := meaning(p, main, slices.Concat([]string{"init", "step"}, spec.Names)...)
			if err != nil {
				t.Fatal(err)
			}
			if b, err = behaviorsOf(s); err != nil {
				t.Fatal(err)
			}
		}
		if path, _, err := b.bad(2+i, 8, 300); path != nil || err != nil {
			t.Errorf("%s holds, but not for %+v: %v\n%s", name, path, err, spec.Text(name))
		}
	}
	return compared
}

// TestTemporalRandom compares goint with the reference on many more specs than TLC could look at.
func TestTemporalRandom(t *testing.T) {
	var compared atomic.Int64
	t.Run("specs", func(t *testing.T) {
		for seed := range uint64(16) {
			t.Run(fmt.Sprint(seed), func(t *testing.T) {
				t.Parallel()
				for k := range uint64(10) {
					compared.Add(int64(randomTemporal(t, specgen.NewTemporal(10_000+seed*100+k, 8, 2+int(k%3)), nil)))
				}
			})
		}
	})
	if n := compared.Load(); n < 1000 {
		t.Errorf("only %d properties", n)
	}
}
