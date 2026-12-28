package conformance

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/reference"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// offs are what the tests switch off: nothing, everything, and each optimization by itself.
func offs() []exec.Optimization {
	out := []exec.Optimization{0, exec.All}
	for o := exec.Optimization(1); o < exec.All; o <<= 1 {
		out = append(out, o)
	}
	return out
}

// steps runs the initial action and the step of a program, from one state after another.
type steps struct {
	m *exec.Model
	w *exec.Worker
}

func newSteps(program *core.Program, o exec.Options) (*steps, error) {
	m, err := exec.New(program, o)
	if err != nil {
		return nil, err
	}
	return &steps{m, m.Worker(new(atomic.Bool))}, nil
}

// next returns the states after another one, by their texts, and the mistakes on the way. A branch ends at its first mistake.
func (s *steps) next(condition int, from exec.State) (next map[string]exec.State, wrong []error) {
	next = map[string]exec.State{}
	for _, b := range s.m.Branches(condition) {
		err := s.w.Next(b, from, func(to exec.State) {
			var vars []string
			for i, v := range to {
				vars = append(vars, fmt.Sprintf("%s = %v", s.m.Vars[i][strings.LastIndex(s.m.Vars[i], ":")+1:], v))
			}
			slices.Sort(vars)
			next[strings.Join(vars, "; ")] = slices.Clone(to)
		})
		if err != nil {
			wrong = append(wrong, err)
		}
	}
	return next, wrong
}

func stateText(state reference.State) string {
	var vars []string
	for name, v := range state {
		vars = append(vars, fmt.Sprintf("%s = %v", name[strings.LastIndex(name, " ")+1:], v))
	}
	slices.Sort(vars)
	return strings.Join(vars, "; ")
}

// compareStates goes through all states of a model, and compares what follows each of them with the reference: the next states, and the mistakes. It returns how many states have
// a mistake, and how many of those that lack a variable.
func compareStates(t *testing.T, p *resolve.Program, main *resolve.Module) (complete, lacking int) {
	t.Helper()
	wrong := 0
	s, err := meaning(p, main, "init", "step")
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	var all []*steps
	for _, off := range offs() {
		one, err := newSteps(program, exec.Options{Off: off})
		if err != nil {
			t.Fatal(err)
		}
		all = append(all, one)
	}
	// With Explain, each mistake must have a place.
	explained, err := newSteps(program, exec.Options{Explain: true})
	if err != nil {
		t.Fatal(err)
	}
	type pair struct {
		is   exec.State
		want reference.State
	}
	seen := map[string]bool{}
	var todo []pair
	step := func(condition int, from pair, text string) {
		next, err := s.Next(condition, from.want)
		want := map[string]reference.State{}
		for _, n := range next {
			want[stateText(n)] = n
		}
		var codes []string
		if err != nil {
			wrong++
			codes = codesOf(err)
		}
		if slices.Contains(codes, reference.TooMany) {
			return
		}
		if err != nil {
			_, mistakes := explained.next(condition, from.is)
			for _, m := range mistakes {
				if e := (*exec.Mistake)(nil); !errors.As(m, &e) || e.Pos.File == nil {
					t.Fatalf("%s has the mistake %v without a place", text, m)
				}
			}
			if len(mistakes) == 0 {
				t.Fatalf("explained: %s has no mistake, and the reference has %v", text, err)
			}
		}
		for i, one := range all {
			got, mistakes := one.next(condition, from.is)
			if s.Forgot && slices.ContainsFunc(mistakes, func(m error) bool { return codesOf(m)[0] == "QNT502" }) {
				continue
			}
			for text := range got {
				if want[text] == nil {
					t.Fatalf("without %b: %s goes to %s, but not in the reference", offs()[i], from.is, text)
				}
			}
			if (len(mistakes) > 0) != (err != nil) || err == nil && len(got) != len(want) {
				t.Fatalf("without %b: %s goes to %d states with the mistakes %v, and the reference has %d states and %v", offs()[i], text, len(got), mistakes, len(want), err)
			}
			for _, m := range mistakes {
				if code := codesOf(m); len(code) != 1 || !slices.Contains(codes, code[0]) {
					t.Fatalf("without %b: %s has the mistake %v, and the reference has %v", offs()[i], text, m, err)
				}
			}
			if i == 0 {
				for _, text := range slices.Sorted(maps.Keys(got)) {
					if !seen[text] {
						seen[text] = true
						todo = append(todo, pair{got[text], want[text]})
					}
				}
			}
		}
	}
	step(0, pair{}, "the start")
	for i := 0; i < len(todo); i++ {
		step(1, todo[i], stateText(todo[i].want))
	}
	complete = wrong
	// An action of a run can forget variables, so the next one starts without them. Here, each variable is missing once.
	names := map[string][]int{}
	for i, name := range all[0].m.Vars {
		short := name[strings.LastIndex(name, ":")+1:]
		names[short] = append(names[short], i)
	}
	for _, from := range todo[:min(len(todo), 5)] {
		for _, name := range slices.Sorted(maps.Keys(from.want)) {
			short := name[strings.LastIndex(name, " ")+1:]
			if len(names[short]) != 1 {
				// Instances have variables with the same name.
				continue
			}
			less := pair{slices.Clone(from.is), maps.Clone(from.want)}
			less.is[names[short][0]] = nil
			delete(less.want, name)
			step(1, less, stateText(less.want)+", without "+short)
		}
	}
	return complete, wrong - complete
}

// codesOf returns the codes of all mistakes in an error.
func codesOf(err error) (codes []string) {
	if many, ok := err.(interface{ Unwrap() []error }); ok {
		for _, e := range many.Unwrap() {
			codes = append(codes, codesOf(e)...)
		}
		return codes
	}
	if e := (*value.Error)(nil); errors.As(err, &e) {
		return []string{e.Code}
	}
	return []string{fmt.Sprint(err)}
}

// TestExecOfStates compares all states of random models with the reference.
func TestExecOfStates(t *testing.T) {
	// A mistake ends the search, so a state with one is as important as the others.
	var states, specs, unset atomic.Int64
	t.Run("models", func(t *testing.T) {
		for seed := range uint64(600) {
			t.Run(strconv.Itoa(int(seed)), func(t *testing.T) {
				t.Parallel()
				m := specgen.NewModel(6000+seed, specgen.Options{Depth: 3, Passed: seed%2 == 0, Nested: seed%3 == 0, Fails: seed >= 200})
				p, main, err := specgen.Load(m.Files)
				if err != nil {
					t.Fatal(err)
				}
				n, lacking := compareStates(t, p, main)
				unset.Add(int64(lacking))
				if n > 0 {
					specs.Add(1)
					states.Add(int64(n))
				}
			})
		}
	})
	if specs.Load() < 50 {
		t.Errorf("only %d models have a mistake, in %d states", specs.Load(), states.Load())
	}
	if unset.Load() < 1000 {
		t.Errorf("only %d states without a variable have a mistake", unset.Load())
	}
	t.Logf("%d models have a mistake, in %d states and %d more that lack a variable", specs.Load(), states.Load(), unset.Load())
}

// TestExecOfModels does it for the smaller models of models.qnt.
func TestExecOfModels(t *testing.T) {
	b, err := os.ReadFile("testdata/models.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var models Models
	if err := json.Unmarshal(b, &models); err != nil {
		t.Fatal(err)
	}
	for name, want := range models.Models {
		if want.States > 10000 {
			continue
		}
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			p := load(t, "models.qnt")
			main, err := p.Main(name)
			if err != nil {
				t.Fatal(err)
			}
			compareStates(t, p, main)
		})
	}
}

// compareTests runs tests, and compares the results with all that the reference has for them.
func compareTests(t *testing.T, p *resolve.Program, main *resolve.Module, tests []string, samples int) {
	t.Helper()
	s, err := meaning(p, main, tests...)
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.ForTests(p, main, tests)
	if err != nil {
		t.Fatal(err)
	}
	var want []map[string]bool
	for i := range tests {
		want = append(want, s.Results(i))
	}
	for _, off := range offs() {
		for _, explain := range []bool{false, true} {
			t.Run(fmt.Sprintf("without %b, explained %v", off, explain), func(t *testing.T) {
				t.Parallel()
				m, err := exec.New(program, exec.Options{Runs: true, Tests: true, Explain: explain, Off: off})
				if err != nil {
					t.Fatal(err)
				}
				r := m.Runner(new(atomic.Bool))
				for i, name := range tests {
					for seed := range uint64(samples) {
						ok, random, _, err := r.Run(i, seed)
						got := strconv.FormatBool(ok)
						if e := (*value.Error)(nil); errors.As(err, &e) {
							got = e.Code
						}
						if !want[i][got] && !want[i][reference.TooMany] {
							t.Errorf("%s is %s (%v), and the reference has %v", name, got, err, slices.Sorted(maps.Keys(want[i])))
							break
						}
						if !random {
							break
						}
					}
				}
			})
		}
	}
}

// TestExecOfTests does it for the tests of tests.qnt and of Quint's examples.
func TestExecOfTests(t *testing.T) {
	compare := func(t *testing.T, path, module string, samples int) {
		t.Parallel()
		p := load(t, path)
		main, err := p.Main(module)
		if err != nil {
			t.Fatal(err)
		}
		tests, _, err := compile.Tests(p, main, func(name string) bool { return strings.HasSuffix(name, "Test") })
		if err != nil {
			t.Fatal(err)
		}
		// A test that needs a constant without a value has none. TestTestLikeQuint of cmd/goint has the tests that goint refuses.
		tests = slices.DeleteFunc(tests, func(name string) bool {
			if name == "hiddenIntTest" {
				// This is the only difference that an optimization makes. The comment at total in internal/exec has the reason.
				return true
			}
			_, err := compile.ForTests(p, main, []string{name})
			return err != nil && (strings.Contains(err.Error(), "QNT500") || strings.Contains(err.Error(), "QNT200"))
		})
		if len(tests) > 0 {
			compareTests(t, p, main, tests, samples)
		}
	}
	for module, most := range TestModules {
		n, err := strconv.Atoi(most)
		if err != nil {
			t.Fatal(err)
		}
		t.Run(module, func(t *testing.T) { compare(t, "tests.qnt", module, min(n, 20)) })
	}
	b, err := os.ReadFile("testdata/upstream.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want Upstream
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	for file, modules := range want.Files {
		for module := range modules {
			t.Run(file+"/"+module, func(t *testing.T) { compare(t, UpstreamDir+"/"+file, module, 20) })
		}
	}
}

// TestExecOfRandom compares the answers about the recorded random specs with those of Quint and TLC, or with the reference.
func TestExecOfRandom(t *testing.T) {
	b, err := os.ReadFile("testdata/random.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want Random
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	for kind, batches := range want.Batches {
		for _, number := range slices.Sorted(maps.Keys(batches)) {
			b := NewRandomBatch(kind, number)
			if b.Texts != nil || len(batches[number].Answers) == 0 {
				continue
			}
			t.Run(fmt.Sprintf("%s/%d", kind, number), func(t *testing.T) {
				t.Parallel()
				if b.Values != nil {
					p, main, err := specgen.Load(map[string]string{"main.qnt": b.Values.Text})
					if err != nil {
						t.Fatal(err)
					}
					compareValues(t, p, main, b.Values.Names)
					return
				}
				files := map[string]string{}
				if b.Temporal != nil {
					files["main.qnt"] = b.Temporal.Text(b.Temporal.Names...)
				} else {
					files = b.Model.Files
				}
				p, main, err := specgen.Load(files)
				if err != nil {
					t.Fatal(err)
				}
				if kind == RandomTests {
					compareTests(t, p, main, b.Model.Tests, 20)
					return
				}
				compareStates(t, p, main)
			})
		}
	}
}

// compareValues compares the values of definitions with those of the reference, in the first state.
func compareValues(t *testing.T, p *resolve.Program, main *resolve.Module, names []string) {
	t.Helper()
	conditions := []string{"init"}
	for _, n := range names {
		conditions = append(conditions, n+" == "+n)
	}
	s, err := meaning(p, main, conditions...)
	if err != nil {
		t.Fatal(err)
	}
	states, err := s.Next(0, nil)
	if err != nil {
		t.Fatal(err)
	}
	var state reference.State
	if len(states) > 0 {
		state = states[0]
	}
	for _, off := range offs() {
		for _, explain := range []bool{false, true} {
			all, err := EvaluateIn(p, main, conditions[:1], names, exec.Options{Off: off, Explain: explain})
			if err != nil {
				t.Fatal(err)
			}
			for i, name := range names {
				want := ""
				v, err := s.Side(i+1, state)
				if e := (*value.Error)(nil); errors.As(err, &e) {
					want = e.Code
				} else {
					want = v.String()
				}
				got := ""
				switch v := all[name].(type) {
				case *value.Error:
					got = v.Code
				case value.Value:
					got = value.Settle(v).String()
				}
				if got != want {
					t.Errorf("without %b: %s is %s, and %s for the reference", off, name, got, want)
				}
			}
		}
	}
}
