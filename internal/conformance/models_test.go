package conformance

import (
	"encoding/json"
	"maps"
	"os"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/exec"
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
			properties := slices.Sorted(maps.Keys(want.Holds))
			program, err := Program(load(t, "models.qnt"), name, properties...)
			if err != nil {
				t.Fatal(err)
			}
			r, err := check.Run(t.Context(), program, check.Options{})
			if err != nil {
				t.Fatal(err)
			}
			if r.States != want.States || !r.Complete {
				t.Errorf("%d states, complete: %v. TLC finds %d", r.States, r.Complete, want.States)
			}
			for i, p := range properties {
				inv := Conditions(i, 1)
				r, err := check.Run(t.Context(), program, check.Options{Invariants: inv})
				if err != nil {
					t.Fatal(err)
				}
				if holds := r.Violated[inv[0]] == nil; holds != want.Holds[p] {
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
	for _, traces := range []map[int]*check.Trace{r.Violated, r.Reached} {
		for condition, trace := range traces {
			if len(trace.Steps) != len(trace.States) || slices.ContainsFunc(trace.Steps, func(es []exec.Event) bool { return es == nil }) {
				t.Errorf("the trace of condition %d has a state without an explanation", condition)
			}
		}
	}
}
