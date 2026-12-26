package check

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"os"
	"runtime"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/eval"
	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/value"
)

const testdata = "../conformance/testdata/"

// models returns the names of the models of the conformance suite, with their properties.
func models(t *testing.T) map[string][]string {
	t.Helper()
	b, err := os.ReadFile(testdata + "models.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want struct {
		Models map[string]struct{ Holds map[string]bool }
	}
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	out := map[string][]string{}
	for name, m := range want.Models {
		out[name] = slices.Sorted(maps.Keys(m.Holds))
	}
	if len(out) == 0 {
		t.Fatal("no models")
	}
	return out
}

func load(t *testing.T, name string) *ir.Spec {
	t.Helper()
	spec, err := ir.ReadFile(testdata + name + ".ir.json")
	if err != nil {
		t.Fatal(err)
	}
	return spec
}

func forModels(t *testing.T, test func(t *testing.T, spec *ir.Spec, properties []string)) {
	for name, properties := range models(t) {
		t.Run(name, func(t *testing.T) {
			spec := load(t, name)
			test(t, spec, given(t, spec, properties))
		})
	}
}

func text(s []value.Value) string { return fmt.Sprint(s) }

// reference is a search that is as simple as possible. It returns the depth of each
// state, and the states after each one.
func reference(t *testing.T, spec *ir.Spec) (depth map[string]int, next map[string]map[string]bool, states []eval.State) {
	t.Helper()
	m, err := eval.Compile(spec, "q::init", "q::step")
	if err != nil {
		t.Fatal(err)
	}
	w := m.Worker(new(atomic.Bool))
	depth, next = map[string]int{}, map[string]map[string]bool{}
	after := func(action string, s eval.State) []eval.State {
		var out []eval.State
		for _, b := range m.Branches(action) {
			if err := w.Next(b, s, func(n eval.State) { out = append(out, slices.Clone(n)) }); err != nil {
				t.Fatal(err)
			}
		}
		return out
	}
	add := func(d int, ss []eval.State) {
		for _, s := range ss {
			if _, ok := depth[text(s)]; !ok {
				depth[text(s)] = d
				states = append(states, s)
			}
		}
	}
	add(0, after("q::init", nil))
	for i := 0; i < len(states); i++ {
		s := states[i]
		ns := after("q::step", s)
		next[text(s)] = map[string]bool{}
		for _, n := range ns {
			next[text(s)][text(n)] = true
		}
		add(depth[text(s)]+1, ns)
	}
	return depth, next, states
}

func TestSearchAgainstReference(t *testing.T) {
	forModels(t, func(t *testing.T, spec *ir.Spec, properties []string) {
		depth, next, states := reference(t, spec)
		m, err := eval.Compile(spec, properties...)
		if err != nil {
			t.Fatal(err)
		}
		// first has the depth of the first state in which each property is true.
		first := map[string]int{}
		w := m.Worker(new(atomic.Bool))
		for _, s := range states {
			for _, p := range properties {
				ok, err := w.Holds(p, s)
				if err != nil {
					t.Fatal(err)
				}
				if d, seen := first[p]; ok && (!seen || depth[text(s)] < d) {
					first[p] = depth[text(s)]
				}
			}
		}

		r, err := Run(t.Context(), spec, Options{Init: "q::init", Step: "q::step", Observations: properties})
		if err != nil {
			t.Fatal(err)
		}
		if !r.Complete || r.States != len(states) || r.Depth != slices.Max(slices.Collect(maps.Values(depth))) {
			t.Errorf("%d states, depth %d, complete %v. want %d states", r.States, r.Depth, r.Complete, len(states))
		}
		if len(r.Reached) != len(first) {
			t.Errorf("reached %d observations, want %d", len(r.Reached), len(first))
		}
		for name, trace := range r.Reached {
			if len(trace.States)-1 != first[name] {
				t.Errorf("%s: the trace has %d steps, want %d", name, len(trace.States)-1, first[name])
			}
			if depth[text(trace.States[0])] != 0 {
				t.Errorf("%s: the trace starts with %v", name, trace.States[0])
			}
			for i, s := range trace.States[1:] {
				if !next[text(trace.States[i])][text(s)] {
					t.Errorf("%s: no step leads from %v to %v", name, trace.States[i], s)
				}
			}
		}
	})
}

// given returns the full names of properties that quint compile got.
func given(t *testing.T, spec *ir.Spec, names []string) []string {
	t.Helper()
	var out []string
	for _, n := range names {
		full, err := spec.Given(n)
		if err != nil {
			t.Fatal(err)
		}
		out = append(out, full)
	}
	return out
}

// TestSameResult checks that neither the workers nor the skipping of branches change a
// result, including its traces.
func TestSameResult(t *testing.T) {
	forModels(t, func(t *testing.T, spec *ir.Spec, properties []string) {
		for _, asInvariants := range []bool{false, true} {
			o := Options{Init: "q::init", Step: "q::step", Workers: 1, noSkip: true}
			if asInvariants {
				o.Invariants = properties
			} else {
				o.Observations = properties
			}
			want, err := Run(t.Context(), spec, o)
			if err != nil {
				t.Fatal(err)
			}
			for i := range 20 {
				o.Workers, o.noSkip = 1+i%8, i%5 == 0
				got, err := Run(t.Context(), spec, o)
				if err != nil {
					t.Fatal(err)
				}
				if g, w := describe(got), describe(want); g != w {
					t.Fatalf("with %+v:\n%s\nwant:\n%s", o, g, w)
				}
			}
		}
	})
}

// TestSkips makes sure that the tests above do test the skipping of branches.
func TestSkips(t *testing.T) {
	spec := load(t, "ghosts_model")
	m, err := eval.Compile(spec, "q::step")
	if err != nil {
		t.Fatal(err)
	}
	var reads [][]string
	for _, b := range m.Branches("q::step") {
		var names []string
		for _, i := range b.Reads {
			full := m.Vars[i]
			names = append(names, full[strings.LastIndex(full, ":")+1:])
		}
		slices.Sort(names)
		reads = append(reads, names)
	}
	want := [][]string{{"n"}, {"last", "n", "seen"}, {"last", "n", "seen"}}
	if !slices.EqualFunc(reads, want, slices.Equal) {
		t.Errorf("the branches read %v, want %v", reads, want)
	}
}

func TestLimits(t *testing.T) {
	spec := load(t, "choices_model")
	o := Options{Init: "q::init", Step: "q::step"}

	limited := o
	limited.MaxStates = 20
	r, err := Run(t.Context(), spec, limited)
	if err != nil {
		t.Fatal(err)
	}
	if r.Complete || r.States <= 20 || r.States > 20+runtime.GOMAXPROCS(0) {
		t.Errorf("%d states, complete %v", r.States, r.Complete)
	}

	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := Run(ctx, spec, o); !errors.Is(err, context.Canceled) {
		t.Errorf("got %v after the cancellation", err)
	}

	unknown := o
	unknown.Invariants = []string{"small", "noSuchThing"}
	if _, err := Run(t.Context(), spec, unknown); err == nil || !strings.Contains(err.Error(), "noSuchThing") {
		t.Errorf("got %v for an unknown invariant", err)
	}
}

// TestLimitsModels runs the models with small limits. They may end a search with an error,
// but never change what it finds. Above all, no violation may disappear.
func TestLimitsModels(t *testing.T) {
	limited := func(err error) bool {
		var e *value.Error
		return errors.As(err, &e) && e.Code == "QNT501"
	}
	var refused, answered int
	forModels(t, func(t *testing.T, spec *ir.Spec, properties []string) {
		for _, asInvariants := range []bool{false, true} {
			o := Options{Init: "q::init", Step: "q::step"}
			if asInvariants {
				o.Invariants = properties
			} else {
				o.Observations = properties
			}
			want, err := Run(t.Context(), spec, o)
			if err != nil {
				t.Fatal(err)
			}
			for _, limits := range [][2]int{{1 << 24, 0}, {2, 0}, {2, 1}, {3, 0}, {5, 5}, {10, 2}} {
				undo := value.SetLimits(limits[0], limits[1])
				got, err := Run(t.Context(), spec, o)
				undo()
				if limited(err) || err == nil && got.Mistake != nil && limited(got.Mistake) {
					refused++
					continue
				}
				if err != nil {
					t.Fatal(err)
				}
				if answered++; describe(got) != describe(want) {
					t.Errorf("with the limits %v and %+v:\n%s\nwant:\n%s", limits, o, describe(got), describe(want))
				}
			}
		}
	})
	if refused == 0 || answered == 0 {
		t.Errorf("%d answers, and %d are refused", answered, refused)
	}
}
