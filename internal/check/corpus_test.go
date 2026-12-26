package check

import (
	"encoding/json"
	"os"
	"path/filepath"
	"runtime/debug"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/resolve"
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
	// Source is the file that IR comes from, and Main its module. They can be empty.
	Source, Main, Init, Step string
	Inv, Obs                 []string
	Want                     struct{ Kind, Inv string }
	States                   int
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
			o := Options{Init: "q::init", Step: "q::step"}
			spec, err := ir.ReadFile(filepath.Join(dir, c.IR))
			if err != nil {
				t.Fatal(err)
			}
			if c.Source == "" {
				// quint compile got both, so that it keeps them.
				o.Invariants, o.Observations = given(t, spec, c.Inv), given(t, spec, c.Obs)
			} else {
				spec, o = fromSource(t, filepath.Join(dir, c.Source), c, spec)
			}
			c.Inv, c.Obs = o.Invariants, o.Observations
			if c.Want.Inv != "" {
				c.Want.Inv = o.Invariants[0]
			}
			test(t, c, spec, o)
		})
	}
}

// fromSource reads the source of a check, and compares it with the output of quint compile.
func fromSource(t *testing.T, path string, c corpusCheck, compiled *ir.Spec) (*ir.Spec, Options) {
	t.Helper()
	p, err := resolve.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	main, err := p.Main(c.Main)
	if err != nil {
		t.Fatal(err)
	}
	spec, names, err := p.Flatten(main, slices.Concat([]string{c.Init, c.Step}, c.Inv, c.Obs)...)
	if err != nil {
		t.Fatal(err)
	}
	from := [][2]string{{names[0], c.Init}, {names[1], c.Step}}
	for i, full := range given(t, compiled, slices.Concat(c.Inv, c.Obs)) {
		from = append(from, [2]string{names[i+2], full})
	}
	for _, d := range compiled.Defs {
		if d.Name == "q::init" {
			from[0][1] = d.Expr.Name
		}
		if d.Name == "q::step" {
			from[1][1] = d.Expr.Name
		}
	}
	if err := conformance.SameProgram(spec, compiled, from); err != nil {
		t.Error(err)
	}
	n := len(c.Inv)
	return spec, Options{Init: names[0], Step: names[1], Invariants: names[2 : 2+n], Observations: names[2+n:]}
}
