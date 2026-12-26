package check

import (
	"encoding/json"
	"os"
	"path/filepath"
	"runtime/debug"
	"testing"

	"github.com/ymmt2005/goint/internal/ir"
)

// TestCorpus checks the specs in the directory GOINT_CORPUS, and compares the results
// with those of TLC. The specs can be private, so they are not in this repository.
//
// manifest.json lists the checks:
//
//	suite   the first part of the name of the test
//	name    the second part
//	ir      the output of quint compile --target=json
//	inv     the invariants. quint compile got them with --invariant, and after them
//	obs     the observations
//	want    kind is holds, keeps or breaks. For the last two, inv is the only invariant
//	states  the number of distinct states that TLC found. 0 is unknown
func TestCorpus(t *testing.T) {
	forCorpus(t, func(t *testing.T, c corpusCheck, spec *ir.Spec, o Options) {
		r, err := Run(t.Context(), spec, o)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("%d states, depth %d", r.States, r.Depth)
		if c.Want.Kind == "breaks" {
			if r.Violated[c.Want.Inv] == nil {
				t.Errorf("%s holds in %d states, but must break", c.Want.Inv, r.States)
			}
			return
		}
		if len(r.Violated) > 0 || !r.Complete {
			t.Errorf("violated: %v, complete: %v", r.Violated, r.Complete)
		}
		for _, o := range c.Obs {
			if r.Reached[o] == nil {
				t.Errorf("%s was not reached", o)
			}
		}
		if c.States != 0 && r.States != c.States {
			t.Errorf("%d states, but TLC finds %d", r.States, c.States)
		}
	})
}

// TestCorpusSameResult checks that neither the number of workers nor the skipping of
// branches changes anything in a result, including the traces.
func TestCorpusSameResult(t *testing.T) {
	forCorpus(t, func(t *testing.T, c corpusCheck, spec *ir.Spec, o Options) {
		if c.States > 100_000 {
			t.Skip("too large for one worker")
		}
		// Mutants end early, and the other models are small enough.
		o.MaxStates = 100_000
		want, err := Run(t.Context(), spec, o)
		if err != nil {
			t.Fatal(err)
		}
		o.Workers, o.noSkip = 1, true
		got, err := Run(t.Context(), spec, o)
		if err != nil {
			t.Fatal(err)
		}
		if w, g := describe(want), describe(got); w != g {
			t.Errorf("one worker without skipping gives another result:\n%.3000s\nwant:\n%.3000s", g, w)
		}
	})
}

type corpusCheck struct {
	Suite, Name, IR string
	Inv, Obs        []string
	Want            struct{ Kind, Inv string }
	States          int
}

func forCorpus(t *testing.T, test func(t *testing.T, c corpusCheck, spec *ir.Spec, o Options)) {
	dir := os.Getenv("GOINT_CORPUS")
	if dir == "" {
		t.Skip("GOINT_CORPUS is not set")
	}
	b, err := os.ReadFile(filepath.Join(dir, "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	// The search makes much garbage, and keeps little of it.
	defer debug.SetGCPercent(debug.SetGCPercent(400))
	var checks []corpusCheck
	if err := json.Unmarshal(b, &checks); err != nil {
		t.Fatal(err)
	}
	for _, c := range checks {
		t.Run(c.Suite+"/"+c.Name, func(t *testing.T) {
			spec, err := ir.ReadFile(filepath.Join(dir, c.IR))
			if err != nil {
				t.Fatal(err)
			}
			// quint compile got both, so that it keeps them.
			c.Inv, c.Obs = given(t, spec, c.Inv), given(t, spec, c.Obs)
			if c.Want.Inv != "" {
				c.Want.Inv = c.Inv[0]
			}
			test(t, c, spec, Options{Init: "q::init", Step: "q::step", Invariants: c.Inv, Observations: c.Obs})
		})
	}
}
