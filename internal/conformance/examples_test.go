package conformance

import (
	"encoding/json"
	"maps"
	"os"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/ir"
)

const examples = "../../examples/oauth"

// TestExamples compares the search with TLC on the checks and the mutants of the examples.
func TestExamples(t *testing.T) {
	b, err := os.ReadFile(examples + "/testdata/want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want Examples
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	if len(want.Checks) == 0 {
		t.Fatal("there are no checks")
	}
	sources, err := HashSources(examples)
	if err != nil {
		t.Fatal(err)
	}
	if !maps.Equal(sources, want.Sources) {
		t.Error("the examples have changed. Run go run ./internal/conformance/gen -only examples")
	}

	type invariant struct{ source, name string }
	holds, broken := map[invariant]bool{}, map[invariant]bool{}
	for _, c := range want.Checks {
		for _, i := range c.Holds {
			holds[invariant{c.Source, i}] = true
		}
		if c.Violated != "" {
			broken[invariant{c.Source, c.Violated}] = true
		}
		t.Run(c.Name, func(t *testing.T) {
			spec, err := ir.ReadFile(examples + "/testdata/" + c.IR)
			if err != nil {
				t.Fatal(err)
			}
			given := func(names ...string) []string {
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
			o := check.Options{Init: "q::init", Step: "q::step", Invariants: given(c.Holds...), Observations: given(c.Reached...)}
			if c.Violated != "" {
				o.Invariants = given(c.Violated)
			}
			r, err := check.Run(t.Context(), spec, o)
			if err != nil {
				t.Fatal(err)
			}
			t.Logf("%d states", r.States)
			explained(t, r)
			if c.Violated != "" {
				if r.Violated[o.Invariants[0]] == nil {
					t.Errorf("%s holds, but TLC finds a violation", c.Violated)
				}
				return
			}
			if len(r.Violated) > 0 || !r.Complete {
				t.Errorf("violated: %v, complete: %v", r.Violated, r.Complete)
			}
			for _, name := range o.Observations {
				if r.Reached[name] == nil {
					t.Errorf("%s was not reached", name)
				}
			}
			if c.States != 0 && r.States != c.States {
				t.Errorf("%d states. TLC finds %d", r.States, c.States)
			}
		})
	}
	for i := range holds {
		if !broken[i] {
			t.Errorf("%s: no check and no mutant breaks %s", i.source, i.name)
		}
	}
}
