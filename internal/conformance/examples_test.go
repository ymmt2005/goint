package conformance

import (
	"maps"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

const examples = "../../examples/oauth"

// TestExamples compares the search with TLC on the checks and the mutants of the examples.
func TestExamples(t *testing.T) {
	var want Examples
	readJSON(t, examples+"/testdata/want.json", &want)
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
			invariants := c.Holds
			if c.Violated != "" {
				invariants = []string{c.Violated}
			}
			program, err := Program(sourceOf(t, &c), c.Module, slices.Concat(invariants, c.Reached)...)
			if err != nil {
				t.Fatal(err)
			}
			o := check.Options{Invariants: Conditions(0, len(invariants)), Observations: Conditions(len(invariants), len(c.Reached))}
			r, err := check.Run(t.Context(), program, o)
			if err != nil {
				t.Fatal(err)
			}
			t.Logf("%d states", r.States)
			explained(t, r.Violated)
			if c.Violated != "" {
				if r.Violated[o.Invariants[0]] == nil {
					t.Errorf("%s holds, but TLC finds a violation", c.Violated)
				}
				return
			}
			if len(r.Violated) > 0 || !r.Complete {
				t.Errorf("violated: %v, complete: %v", r.Violated, r.Complete)
			}
			if len(o.Observations) > 0 {
				o.StopWhenReached = true
				first, err := check.Run(t.Context(), program, o)
				if err != nil || len(first.Reached) == 0 {
					t.Fatalf("got %+v, error %v", first, err)
				}
				explained(t, first.Reached)
			}
			for i, condition := range o.Observations {
				if r.Reached[condition] == nil {
					t.Errorf("%s was not reached", c.Reached[i])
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

// sourceOf reads the source of a check, with the changes of the mutant.
func sourceOf(t *testing.T, c *Check) *resolve.Program {
	t.Helper()
	path := filepath.Join(examples, c.Source)
	if c.Mutant == "" {
		return load(t, path)
	}
	f, err := syntax.ParseFile(path)
	if err != nil {
		t.Fatal(err)
	}
	mutants, err := mutant.Read(f)
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range mutants {
		if m.Name != c.Mutant {
			continue
		}
		p, err := resolve.LoadWith(path, func(name string) ([]byte, error) {
			if name == path {
				return []byte(m.Source()), nil
			}
			return os.ReadFile(name)
		})
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	t.Fatalf("%s has no mutant %q", path, c.Mutant)
	return nil
}
