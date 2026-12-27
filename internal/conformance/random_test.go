package conformance

import (
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/lower"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/sim"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
	"github.com/ymmt2005/goint/internal/value"
)

// randomDeviations are the texts for which goint differs from Quint, by their seeds.
var randomDeviations = map[RandomKind]map[uint64]string{
	RandomSentences: {
		130:  "a local definition without a body ends before a list. goint takes the list for arguments of its type",
		794:  "a local definition without a body ends before a parenthesis. goint takes that for arguments of its type",
		991:  "a definition ends at a minus, and only a match around it shows that",
		1763: "Quint loses the parameters of a type that is another name for one type",
	},
	RandomDamaged: {991: "as in the sentence 991"},
}

// valueDeviations are the random expressions for which goint gives something else than Quint.
var valueDeviations = map[string]string{}

// TestRandom compares goint with the answers of Quint and TLC about random specs.
func TestRandom(t *testing.T) {
	b, err := os.ReadFile("testdata/random.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want Random
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	for kind, n := range RandomBatches() {
		batches := want.Batches[kind]
		if len(batches) != n {
			t.Errorf("%s: there are answers for %d batches, want %d", kind, len(batches), n)
		}
		refused := 0
		for _, a := range batches {
			if len(a.Answers) == 0 {
				refused++
			}
		}
		if refused > n/3 {
			t.Errorf("%s: Quint refuses %d of the %d batches, so that they check nothing", kind, refused, n)
		}
		for _, number := range slices.Sorted(maps.Keys(batches)) {
			t.Run(fmt.Sprintf("%s/%d", kind, number), func(t *testing.T) {
				t.Parallel()
				b := NewRandomBatch(kind, number)
				if b.Hash() != batches[number].Specs {
					t.Fatal("the generator writes other specs now. Record the answers of Quint again")
				}
				if len(batches[number].Answers) == 0 {
					t.Skip("Quint refuses this spec, although it is correct")
				}
				compareRandom(t, kind, number, b, batches[number].Answers)
			})
		}
	}
}

func compareRandom(t *testing.T, kind RandomKind, number int, b *RandomBatch, want []string) {
	switch {
	case b.Values != nil:
		got, err := Evaluate(b.Values)
		if err != nil {
			t.Fatalf("%v\n%s", err, b.Values.Text)
		}
		for i, name := range b.Values.Names {
			var answer string
			switch v := got[name].(type) {
			case value.Value:
				answer = Hash(v.String())
			case *value.Error:
				if strings.Contains(v.Message, "several values") {
					// Quint takes one of them.
					continue
				}
				answer = v.Code
				if v.Code == "QNT503" && want[i] == "QNT501" && v.Message == "Division by zero" {
					// Quint has this code for % if it is written out.
					continue
				}
			}
			switch _, deviates := valueDeviations[fmt.Sprintf("%s/%d/%s", kind, number, name)]; {
			case deviates && answer == want[i]:
				t.Errorf("%s: Quint agrees now, so this is no deviation any more", name)
			case !deviates && answer != want[i]:
				t.Errorf("%s: goint gives %v, and Quint does not:\n%s", name, got[name], definitionOf(b.Values.Text, name))
			}
		}
	case kind == RandomTests:
		got, err := testsOf(t, b.Model)
		if err != nil {
			t.Fatalf("%v\n%s", err, allFiles(b.Model))
		}
		for i, name := range b.Model.Tests {
			if got[i] != want[i] {
				t.Errorf("%s: goint gives %s, and Quint %s\n%s", name, got[i], want[i], allFiles(b.Model))
			}
		}
	case kind == RandomModels:
		got, err := verifyModel(t, b.Model)
		if err != nil {
			t.Fatalf("%v\n%s", err, allFiles(b.Model))
		}
		if !slices.Equal(got, want) {
			t.Errorf("goint finds %v, and TLC %v for the number of states and %v\n%s", got, want, b.Model.Invariants, allFiles(b.Model))
		}
	default:
		for i, text := range b.Texts {
			var answer string
			var err error
			if kind == RandomChanged {
				answer, err = checkText(text)
			} else {
				answer, err = parseText(text)
			}
			seed := uint64(number*perText + i)
			switch _, deviates := randomDeviations[kind][seed]; {
			case deviates && answer == want[i]:
				t.Errorf("seed %d: Quint agrees now, so this is no deviation any more", seed)
			case !deviates && answer != want[i]:
				t.Errorf("seed %d: goint gives %s, and Quint %s: %v\n%s", seed, answer, want[i], err, text)
			}
		}
	}
}

// definitionOf cuts a definition of an expression out of a module.
func definitionOf(text, name string) string {
	_, rest, _ := strings.Cut(text, "def "+name+" = ")
	rest, _, _ = strings.Cut(rest, "\n  def c_")
	return rest
}

func allFiles(m *specgen.Model) string {
	var b strings.Builder
	for _, name := range slices.Sorted(maps.Keys(m.Files)) {
		fmt.Fprintf(&b, "// %s\n%s", name, m.Files[name])
	}
	return b.String()
}

func parseText(text string) (string, error) {
	f, err := syntax.Parse("text.qnt", text)
	if err != nil {
		return Refused, err
	}
	return HashTree(TreeOf(f.Modules)), nil
}

func checkText(text string) (string, error) {
	p, err := resolve.LoadWith("text.qnt", func(path string) ([]byte, error) {
		if strings.HasSuffix(path, "text.qnt") {
			return []byte(text), nil
		}
		return nil, fs.ErrNotExist
	})
	if err != nil {
		return Refused, err
	}
	info, err := types.Check(p)
	if err != nil {
		return Refused, err
	}
	if err := lower.Check(p, info); err != nil {
		return Refused, err
	}
	return Accepted, nil
}

// testsOf returns the results of the tests of a model, as RandomTests has them.
func testsOf(t *testing.T, m *specgen.Model) ([]string, error) {
	p, main, err := specgen.Load(m.Files)
	if err != nil {
		return nil, err
	}
	if _, _, err := compile.Tests(p, main, func(string) bool { return true }); err != nil {
		return nil, err
	}
	program, err := compile.ForTests(p, main, m.Tests)
	if err != nil {
		return nil, err
	}
	out := make([]string, len(m.Tests))
	err = sim.Test(t.Context(), program, sim.Options{Seed: 1, Samples: 1, Workers: 1}, func(r *sim.Result) {
		var e *value.Error
		switch {
		case r.OK:
			out[r.Test] = Passed
		case errors.As(r.Err, &e):
			out[r.Test] = e.Code
		default:
			// The test is false.
			out[r.Test] = "QNT511"
		}
	})
	return out, err
}

// verifyModel returns the number of states and what the invariants are, as RandomModels has them.
func verifyModel(t *testing.T, m *specgen.Model) ([]string, error) {
	p, main, err := specgen.Load(m.Files)
	if err != nil {
		return nil, err
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, m.Invariants)
	if err != nil {
		return nil, err
	}
	all, err := check.Run(t.Context(), program, check.Options{Workers: 1})
	if err != nil {
		return nil, err
	}
	out := []string{strconv.Itoa(all.States)}
	for i := range m.Invariants {
		r, err := check.Run(t.Context(), program, check.Options{Invariants: Conditions(i, 1), Workers: 1})
		if err != nil {
			return nil, err
		}
		answer := Holds
		if len(r.Violated) > 0 {
			answer = Violated
		}
		out = append(out, answer)
	}
	return out, nil
}

// TestRandomValues evaluates expressions that must have a value.
func TestRandomValues(t *testing.T) {
	t.Parallel()
	for seed := range uint64(300) {
		v := specgen.NewValues(1000+seed, 20, 4, false)
		if seed%2 == 0 {
			v = specgen.NewLibrary(1000+seed, 20, 3)
		}
		got, err := Evaluate(v)
		if err != nil {
			t.Fatalf("%v\n%s", err, v.Text)
		}
		for n, x := range got {
			if e, ok := x.(*value.Error); ok && !strings.Contains(e.Message, "several values") {
				t.Errorf("seed %d: %s: %v", seed, n, e)
			}
		}
	}
}

// TestRunLikeVerify compares simulations with a search of all states.
func TestRunLikeVerify(t *testing.T) {
	t.Parallel()
	found, missed := 0, 0
	for seed := range uint64(300) {
		m := specgen.NewModel(1000+seed, specgen.Options{Depth: 3, Passed: seed%2 == 0, Nested: true})
		p, main, err := specgen.Load(m.Files)
		if err != nil {
			t.Fatal(err)
		}
		program, err := compile.Module(p, main, []string{"init", "step"}, m.Invariants)
		if err != nil {
			t.Fatal(err)
		}
		for i, inv := range m.Invariants {
			all, err := check.Run(t.Context(), program, check.Options{Invariants: Conditions(i, 1)})
			if err != nil {
				t.Fatalf("seed %d: %v", seed, err)
			}
			run, err := sim.Simulate(t.Context(), program, sim.Simulation{
				Invariants: Conditions(i, 1), MaxSteps: 20, Options: sim.Options{Seed: 1, Samples: 500},
			})
			if e := (*check.SpecError)(nil); errors.As(err, &e) {
				t.Fatalf("seed %d: %v", seed, err)
			} else if err != nil {
				t.Fatal(err)
			}
			switch short := all.Violated[2+i]; {
			case run.Trace == nil && short != nil:
				missed++
				if all.Depth <= 1 {
					t.Errorf("seed %d: 500 samples do not find that %s is false after %d steps", seed, inv, len(short.States)-1)
				}
			case run.Trace != nil && short == nil:
				t.Errorf("seed %d: %s is always true, but false in a simulation", seed, inv)
			case run.Trace != nil && len(run.Trace.States) < len(short.States):
				t.Errorf("seed %d: a simulation breaks %s after %d steps, and the shortest way has %d", seed, inv, len(run.Trace.States)-1, len(short.States)-1)
			case run.Trace != nil:
				found++
			}
		}
	}
	t.Logf("simulations found %d violations, and missed %d", found, missed)
	if found < 100 {
		t.Errorf("only %d violations, so this test compares almost nothing", found)
	}
}

// TestHiddenChoices passes operators through layers of definitions, which can hide what the operators do. With one that has no nondet, a spec is
// always correct. With one that has, it is correct only if no value depends on the choice. What the checker accepts, goint verify and goint run have to accept too, with the same
// answer.
func TestHiddenChoices(t *testing.T) {
	const coin = "{ nondet c = Set(true, false).oneOf(); c == k }"
	accepted, refused := 0, 0
	for seed := range uint64(2000) {
		for _, operator := range []string{"not(k)", coin} {
			text := specgen.NewLayers(seed, 2+int(seed%4), operator)
			if _, err := checkText(text); err != nil {
				if operator != coin {
					t.Fatalf("seed %d: refused: %v\n%s", seed, err, text)
				}
				refused++
				continue
			}
			if operator == coin {
				accepted++
			}
			p, main, err := specgen.Load(map[string]string{"main.qnt": text})
			if err != nil {
				t.Fatal(err)
			}
			program, err := compile.Module(p, main, []string{"init", "step"}, nil)
			if err != nil {
				t.Fatal(err)
			}
			all, err := check.Run(t.Context(), program, check.Options{Workers: 1})
			if err != nil {
				t.Fatalf("seed %d: goint verify refuses what the checker accepts: %v\n%s", seed, err, text)
			}
			run, err := sim.Simulate(t.Context(), program, sim.Simulation{MaxSteps: 1, Options: sim.Options{Seed: 1, Samples: 1000, Workers: 1}})
			if err != nil {
				t.Fatalf("seed %d: goint run refuses what goint verify accepts: %v\n%s", seed, err, text)
			}
			// If a value came from a nondet, it would be another one in each sample, and not here.
			if possible := run.Longest > 0; possible != all.Stepped {
				t.Errorf("seed %d: the step is possible in goint run: %v, and in goint verify: %v\n%s", seed, possible, all.Stepped, text)
			}
		}
	}
	if accepted < 100 || refused < 100 {
		t.Errorf("%d specs with a nondet accepted and %d refused, so this test compares almost nothing", accepted, refused)
	}
}
