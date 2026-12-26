package conformance

import (
	"encoding/json"
	"maps"
	"os"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/eval"
	"github.com/ymmt2005/goint/internal/ir"
)

// TestModels compares the search with TLC on every model of models.qnt.
func TestModels(t *testing.T) {
	b, err := os.ReadFile("testdata/models.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var models Models
	if err := json.Unmarshal(b, &models); err != nil {
		t.Fatal(err)
	}
	if len(models.Models) == 0 {
		t.Fatal("the suite has no models")
	}
	for name, want := range models.Models {
		t.Run(name, func(t *testing.T) {
			spec, err := ir.ReadFile("testdata/" + name + ".ir.json")
			if err != nil {
				t.Fatal(err)
			}
			o := check.Options{Init: "q::init", Step: "q::step"}
			r, err := check.Run(t.Context(), spec, o)
			if err != nil {
				t.Fatal(err)
			}
			if r.States != want.States || !r.Complete {
				t.Errorf("%d states, complete: %v. TLC finds %d", r.States, r.Complete, want.States)
			}
			for _, p := range slices.Sorted(maps.Keys(want.Holds)) {
				full, err := spec.Given(p)
				if err != nil {
					t.Fatal(err)
				}
				o.Invariants = []string{full}
				r, err := check.Run(t.Context(), spec, o)
				if err != nil {
					t.Fatal(err)
				}
				if holds := r.Violated[full] == nil; holds != want.Holds[p] {
					t.Errorf("%s holds: %v. TLC says %v", p, holds, want.Holds[p])
				}
				explained(t, r)
			}
		})
	}
}

// explained checks that each state of each trace has something that led to it.
func explained(t *testing.T, r *check.Result) {
	t.Helper()
	for _, traces := range []map[string]*check.Trace{r.Violated, r.Reached} {
		for name, trace := range traces {
			if len(trace.Steps) != len(trace.States) || slices.ContainsFunc(trace.Steps, func(es []eval.Event) bool { return es == nil }) {
				t.Errorf("the trace of %s has a state without an explanation", name)
			}
		}
	}
}
