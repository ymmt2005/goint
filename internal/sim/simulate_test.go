package sim

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// model is a module with its properties.
type model struct {
	name    string
	program *core.Program
	o       Simulation
}

// models returns the modules of the examples that have invariants, and those of the suite.
func models(t *testing.T) []model {
	t.Helper()
	var out []model
	for file, only := range map[string][]string{
		"../../examples/oauth/client_assertion.qnt": nil,
		"../../examples/oauth/code_flow.qnt":        nil,
		"../../examples/oauth/device.qnt":           nil,
		"../../examples/oauth/dpop.qnt":             nil,
		"../../examples/oauth/id_token.qnt":         nil,
		"../../examples/oauth/jwt_grant.qnt":        nil,
		"../../examples/oauth/key_rotation.qnt":     nil,
		"../../examples/oauth/refresh.qnt":          nil,
		"../../benchmark/two_phase.qnt":             {"two_phase_6"},
		"../conformance/verify.qnt": {
			"counter", "random", "mistake", "ring", "two_instances", "mistake_after_reached", "mistake_on_one_way", "forgets", "reads_too_early",
		},
	} {
		p, err := resolve.Load(file)
		if err != nil {
			t.Fatal(err)
		}
		if only == nil {
			for _, m := range p.Modules {
				if strings.Contains(m.Name, "_") && !strings.HasSuffix(file, "/"+m.Name+".qnt") {
					only = append(only, m.Name)
				}
			}
		}
		for _, name := range only {
			m, err := p.Main(name)
			if err != nil {
				t.Fatal(err)
			}
			var props []string
			var invariants int
			for i, qualifier := range []string{"invariant", "observation"} {
				ps, _ := p.Properties(m, qualifier)
				for _, p := range ps {
					props = append(props, p.Name)
				}
				if i == 0 {
					invariants = len(ps)
				}
			}
			program, err := compile.Module(p, m, []string{"init", "step"}, props)
			if err != nil {
				t.Fatal(err)
			}
			out = append(out, model{name, program, Simulation{
				Invariants: conformance.Conditions(0, invariants), Observations: conformance.Conditions(invariants, len(props)-invariants), MaxSteps: 20,
			}})
		}
	}
	if len(out) < 25 {
		t.Fatalf("only %d models", len(out))
	}
	return out
}

func forModels(t *testing.T, f func(t *testing.T, p *core.Program, o Simulation)) {
	for _, m := range models(t) {
		t.Run(m.name, func(t *testing.T) {
			t.Parallel()
			f(t, m.program, m.o)
		})
	}
}

// text describes an outcome with everything but the trace, and the last state.
func text(o *Outcome, err error) string {
	if o == nil {
		return fmt.Sprint(err)
	}
	c := *o
	last := ""
	if c.Trace != nil && len(c.Trace.States) > 0 {
		last = fmt.Sprint(len(c.Trace.States), c.Trace.States[len(c.Trace.States)-1])
	}
	var traces []string
	for _, t := range c.Traces {
		traces = append(traces, fmt.Sprint(t.States))
	}
	c.Trace, c.Traces, c.long = nil, nil, nil
	return fmt.Sprintf("%+v %s %v %q", c, last, err, traces)
}

// TestSteps checks each step of a sample against the exhaustive search, which has other code for the actions. It must allow the step.
func TestSteps(t *testing.T) {
	forModels(t, func(t *testing.T, p *core.Program, o Simulation) {
		if strings.HasSuffix(t.Name(), "/forgets") || strings.HasSuffix(t.Name(), "/reads_too_early") {
			t.Skip("the search does not allow its step")
		}
		all, err := exec.New(p, exec.Options{})
		if err != nil {
			t.Fatal(err)
		}
		w := all.Worker(new(atomic.Bool))
		m, err := exec.New(p, exec.Options{Runs: true})
		if err != nil {
			t.Fatal(err)
		}
		r := m.Runner(new(atomic.Bool))
		// possible returns the states after an action.
		possible := func(action int, s exec.State) map[string]bool {
			out := map[string]bool{}
			for _, b := range all.Branches(action) {
				if err := w.Next(b, s, func(n exec.State) { out[fmt.Sprint(n)] = true }); err != nil {
					return nil
				}
			}
			return out
		}
		steps := 0
		for seed := range uint64(40) {
			r.Begin(seed)
			var s exec.State
			action := check.Init
			for range o.MaxSteps {
				next := possible(action, s)
				if next == nil {
					break
				}
				ok, err := r.Do(action)
				if err != nil {
					t.Fatalf("seed %d: only the simulation finds the mistake %v", seed, err)
				}
				if !ok {
					break
				}
				s = slices.Clone(r.State())
				if !next[fmt.Sprint(s)] {
					t.Fatalf("seed %d: the action %d does not lead to %v", seed, action, s)
				}
				steps++
				action = check.Step
			}
		}
		if steps < 40 {
			t.Errorf("only %d steps", steps)
		}
	})
}

// TestWorkers checks that the number of workers makes no difference, and that the states that a worker remembers make none.
func TestWorkers(t *testing.T) {
	ended := new(atomic.Int32)
	t.Run("models", func(t *testing.T) {
		forModels(t, func(t *testing.T, p *core.Program, o Simulation) {
			o.Samples, o.Longest = 300, 3
			for _, stop := range []bool{false, true} {
				o.StopWhenReached = stop
				// With 2, the first sample of mistake_on_one_way has no mistake.
				for _, seed := range []uint64{0, 2, 1 << 63, ^uint64(0) - 9} {
					o.Seed = seed
					want := text(simple(t, p, o))
					for _, workers := range []int{1, 2, 7} {
						o.Workers = workers
						got, err := Simulate(t.Context(), p, o)
						if got != nil && got.Samples < o.Samples {
							ended.Add(1)
						}
						if got := text(got, err); got != want {
							t.Fatalf("%d workers, seed %d:\ngot  %s\nwant %s", workers, seed, got, want)
						}
					}
				}
			}
		})
	})
	if ended.Load() < 50 {
		t.Errorf("only %d simulations ended before the last sample", ended.Load())
	}
}

// simple is a simulation without anything clever.
func simple(t *testing.T, p *core.Program, o Simulation) (*Outcome, error) {
	t.Helper()
	m, err := exec.New(p, exec.Options{Runs: true, Explain: true, Off: exec.All})
	if err != nil {
		t.Fatal(err)
	}
	out := &Outcome{Observed: make([]int, len(o.Observations)), Shortest: 1 << 30}
	var good []*check.Trace
	for i := range o.Samples {
		out.Samples++
		seed := o.Seed + uint64(i)
		r := m.Runner(new(atomic.Bool))
		r.Begin(seed)
		steps := -1
		seen := map[int]bool{}
		for ; steps < o.MaxSteps; steps++ {
			ok, err := r.Do(map[bool]int{true: check.Init, false: check.Step}[steps < 0])
			end := &Outcome{Samples: i + 1, Seed: seed}
			if err != nil {
				end.Trace = traceOf(m, r.Trace())
				return end, &check.SpecError{Trace: end.Trace, Err: err}
			}
			if !ok {
				break
			}
			end.Trace = traceOf(m, r.Trace())
			for i, v := range r.State() {
				if v == nil && !slices.Contains(out.Unset, m.Vars[i]) {
					out.Unset = append(out.Unset, m.Vars[i])
				}
			}
			var mistake *check.SpecError
			for _, p := range o.Invariants {
				if ok, err := r.Holds(p); err != nil && mistake == nil {
					mistake = &check.SpecError{Property: p, Trace: end.Trace, Err: err}
				} else if err == nil && !ok {
					end.Violated = append(end.Violated, p)
				}
			}
			if len(end.Violated) > 0 {
				for _, p := range o.Observations {
					if seen[p] {
						end.Reached = append(end.Reached, p)
					}
				}
				return end, nil
			}
			for _, p := range o.Observations {
				if seen[p] || mistake != nil {
					continue
				}
				ok, err := r.Holds(p)
				if err != nil {
					mistake = &check.SpecError{Property: p, Trace: end.Trace, Err: err}
				}
				if seen[p] = ok; ok {
					end.Reached = append(end.Reached, p)
				}
			}
			if mistake != nil {
				end.Reached = nil
				return end, mistake
			}
			if len(end.Reached) > 0 && o.StopWhenReached {
				return end, nil
			}
		}
		if steps < 0 {
			out.Impossible++
			continue
		}
		good = append(good, traceOf(m, r.Trace()))
		out.Steps += steps
		out.Shortest, out.Longest = min(out.Shortest, steps), max(out.Longest, steps)
		for i, p := range o.Observations {
			if seen[p] {
				out.Observed[i]++
			}
		}
	}
	if out.Impossible == out.Samples {
		out.Shortest = 0
	}
	slices.SortStableFunc(good, func(a, b *check.Trace) int { return len(b.States) - len(a.States) })
	out.Traces = good[:min(o.Longest, len(good))]
	return out, nil
}

// TestAssumptions checks that nothing runs if the spec assumes something false, as with goint verify.
func TestAssumptions(t *testing.T) {
	p, m, err := specgen.Load(map[string]string{"main.qnt": `module votes {
  const N: int
  const Q: int
  assume majority = 2 * Q > N
}
module main {
  import votes(N = 4, Q = 2).*
  var x: int
  action init = x' = Q
  action step = x' = x
  val inv = x > 0
  run aTest = init.expect(x == Q)
}`})
	if err != nil {
		t.Fatal(err)
	}
	const want = "is false"
	program, err := compile.Module(p, m, []string{"init", "step"}, []string{"inv"})
	if err != nil {
		t.Fatal(err)
	}
	_, err = Simulate(t.Context(), program, Simulation{Invariants: []int{2}, MaxSteps: 2, Options: Options{Samples: 2}})
	if err == nil || !strings.Contains(err.Error(), "the assumption majority") || !strings.Contains(err.Error(), want) {
		t.Errorf("Simulate: got %v", err)
	}
	program, err = compile.ForTests(p, m, []string{"aTest"})
	if err != nil {
		t.Fatal(err)
	}
	err = Test(t.Context(), program, Options{Samples: 1}, func(r *Result) { t.Errorf("test %d ran", r.Test) })
	if err == nil || !strings.Contains(err.Error(), "the assumption majority") || !strings.Contains(err.Error(), want) {
		t.Errorf("Test: got %v", err)
	}
}

// TestInterrupt checks that each loop without an end stops soon.
func TestInterrupt(t *testing.T) {
	p, err := resolve.Load("../conformance/verify.qnt")
	if err != nil {
		t.Fatal(err)
	}
	m, err := p.Main("endless")
	if err != nil {
		t.Fatal(err)
	}
	const forever = 1 << 40
	simulate := func(samples, steps int, step string) func(context.Context) error {
		return func(ctx context.Context) error {
			program, err := compile.Module(p, m, []string{"init", step}, []string{"positive"})
			if err != nil {
				t.Fatal(err)
			}
			_, err = Simulate(ctx, program, Simulation{Invariants: []int{2}, MaxSteps: steps, Options: Options{Samples: samples}})
			return err
		}
	}
	test := func(name string) func(context.Context) error {
		return func(ctx context.Context) error {
			program, err := compile.ForTests(p, m, []string{name})
			if err != nil {
				t.Fatal(err)
			}
			return Test(ctx, program, Options{Samples: forever}, func(*Result) {})
		}
	}
	for name, run := range map[string]func(context.Context) error{
		"samples":          simulate(forever, 1, "step"),
		"steps":            simulate(1, forever, "step"),
		"stuck samples":    simulate(forever, 1, "all { false, step }"),
		"choices":          simulate(1, 1, "{ nondet x = 1.to(60).setOfMaps(Bool).oneOf() all { x.keys() == Set(), step } }"),
		"steps of a test":  test("longTest"),
		"samples of tests": test("manyTest"),
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ctx, cancel := context.WithTimeout(t.Context(), 200*time.Millisecond)
			defer cancel()
			done := make(chan error, 1)
			go func() { done <- run(ctx) }()
			select {
			case err := <-done:
				if !errors.Is(err, context.DeadlineExceeded) {
					t.Errorf("got %v", err)
				}
			case <-time.After(10 * time.Second):
				t.Fatal("it does not stop")
			}
		})
	}
}

// TestSamples checks that n samples of a test give what n single ones with the next seeds give, so that none is left out or too many.
func TestSamples(t *testing.T) {
	// If a set has fewer than 100 elements, a test looks for one with which it passes.
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var x: int
  run rareTest = { nondet i = 1.to(240).oneOf() all { i % 12 != 7, x' = i } }
  run mistakeTest = { nondet i = 1.to(240).oneOf() x' = 1 / (i % 12 - 7) }
}`})
	if err != nil {
		t.Fatal(err)
	}
	tests := map[string]*core.Program{}
	for _, name := range []string{"rareTest", "mistakeTest"} {
		if tests[name], err = compile.ForTests(p, main, []string{name}); err != nil {
			t.Fatal(err)
		}
	}
	run := func(name string, seed uint64, samples, workers int) *Result {
		var out *Result
		err := Test(t.Context(), tests[name], Options{Seed: seed, Samples: samples, Workers: workers}, func(r *Result) { out = r })
		if err != nil {
			t.Fatal(err)
		}
		return out
	}
	const most = 30
	for name := range tests {
		failures := 0
		for seed := uint64(0); seed < 40*most; seed += most {
			first := most
			for i := range most {
				if !run(name, seed+uint64(i), 1, 1).OK {
					first = i
					break
				}
			}
			for _, n := range []int{first, first + 1, most} {
				if n < 1 || n > most {
					continue
				}
				for _, workers := range []int{1, 4} {
					r := run(name, seed, n, workers)
					fails := first < n
					if r.OK == fails || !fails && r.Samples != n || fails && (r.Samples != first+1 || r.Seed != seed+uint64(first)) {
						t.Fatalf("%s: seed %d, %d samples, %d workers: %+v, but the first sample that fails is number %d", name, seed, n, workers, r, first)
					}
				}
			}
			if first < most {
				failures++
			}
		}
		if failures < 10 {
			t.Errorf("%s fails only for %d seeds", name, failures)
		}
	}
}

// TestKnownStates checks that the sampler never takes a state for another one, even if both have the same hash. It would not check the invariants there.
func TestKnownStates(t *testing.T) {
	one, two := value.Int(1), value.Int(2)
	states := []exec.State{{nil, nil}, {nil, one}, {one, nil}, {one, one}, {one, two}, {two, one}, {value.Bool(true), one}}
	for i, a := range states {
		var k known
		at, ok := k.find(a, 0)
		if ok || at < 0 {
			t.Fatalf("%v is known at the start: %d, %v", a, at, ok)
		}
		if _, ok := k.find(a, 0); ok {
			t.Errorf("%v is known although it was not stored", a)
		}
		k.stored[at] = true
		if again, ok := k.find(a, 0); !ok || again != at {
			t.Errorf("%v is not known after it was stored", a)
		}
		for j, b := range states {
			// other has the place and the hash of b. Then a is there with the same hash.
			var other known
			at, _ := other.find(b, 0)
			copy(other.states[at*len(a):], a)
			other.stored[at] = true
			if _, ok := other.find(b, 0); ok != (i == j) {
				t.Errorf("%v is known: %v, and %v is there", b, ok, a)
			}
			if _, ok := other.find(b, 0); ok != (i == j) {
				t.Errorf("%v is known: %v, although it only took the place of %v", b, ok, a)
			}
		}
	}
	huge := value.Powerset(value.Interval(one, value.Int(60)))
	var k known
	if at, ok := k.find(exec.State{one, huge}, 0); at != -1 || ok {
		t.Errorf("a state with a set that is not listed has the place %d, and is known: %v", at, ok)
	}
}

// TestProgress checks that a long simulation says how far it is, and that it can end there.
func TestProgress(t *testing.T) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": "module main {\n var x: int\n action init = x' = 0\n action step = x' = 1 - x\n}"})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	const most = 1 << 40
	calls := 0
	_, err = Simulate(ctx, program, Simulation{MaxSteps: 10, Options: Options{Samples: most, Workers: 2}, Progress: func(n int) {
		if calls++; n < 1 || n >= most {
			t.Errorf("%d samples", n)
		}
		cancel()
	}})
	if !errors.Is(err, context.Canceled) || calls == 0 {
		t.Errorf("%d calls, and the error %v", calls, err)
	}
}

// TestSamplesOfSimulation checks that a sample of a simulation does not depend on the samples before it, and that none is left out or too many.
func TestSamplesOfSimulation(t *testing.T) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var x: int
  var y: int
  // The second way reads variables that have no value yet.
  action init = { nondet i = 1.to(240).oneOf() if (i % 6 != 0) all { x' = i % 6, y' = 0 } else all { x' = x + 1, y' = y } }
  action step = { nondet i = 1.to(240).oneOf() all { x != 5, x' = (x + i) % 9, if (i % 2 == 0) y' = y else y' = y + 1 } }
  invariant few = y < 3
  observation eight = x == 8
}`})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, []string{"few", "eight"})
	if err != nil {
		t.Fatal(err)
	}
	run := func(seed uint64, samples, workers int, stop bool) string {
		o := Simulation{Invariants: []int{2}, Observations: []int{3}, StopWhenReached: stop, MaxSteps: 4}
		o.Options = Options{Seed: seed, Samples: samples, Workers: workers}
		out, err := Simulate(t.Context(), program, o)
		if out.Trace != nil {
			return fmt.Sprint(out.Samples, out.Seed, out.Violated, out.Reached, out.Trace.States, err)
		}
		return fmt.Sprint(out.Samples, out.Impossible, out.Observed, out.Shortest, out.Longest, out.Steps, err)
	}
	ended, passed := 0, 0
	for seed := range uint64(300) {
		for _, stop := range []bool{false, true} {
			const n = 4
			want, sum := "", &Outcome{Samples: n, Observed: []int{0}, Shortest: 1 << 30}
			for i := range uint64(n) {
				o := Simulation{Invariants: []int{2}, Observations: []int{3}, StopWhenReached: stop, MaxSteps: 4}
				o.Options = Options{Seed: seed + i, Samples: 1, Workers: 1}
				one, err := Simulate(t.Context(), program, o)
				if one.Trace != nil {
					want = fmt.Sprint(i+1, one.Seed, one.Violated, one.Reached, one.Trace.States, err)
					ended++
					break
				}
				sum.Impossible += one.Impossible
				sum.Observed[0] += one.Observed[0]
				sum.Steps += one.Steps
				sum.Shortest, sum.Longest = min(sum.Shortest, one.Shortest), max(sum.Longest, one.Longest)
			}
			if want == "" {
				want = fmt.Sprint(n, sum.Impossible, sum.Observed, sum.Shortest, sum.Longest, sum.Steps, nil)
				passed++
			}
			for _, workers := range []int{1, 3} {
				if got := run(seed, n, workers, stop); got != want {
					t.Fatalf("seed %d, %d workers: %s, but the single samples give %s", seed, workers, got, want)
				}
			}
		}
	}
	if ended < 50 || passed < 50 {
		t.Errorf("%d simulations ended early, and %d did not", ended, passed)
	}
}
