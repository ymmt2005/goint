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

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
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

// load compiles a module of the conformance suite. The properties are the conditions from 2 on.
func load(t *testing.T, name string, properties ...string) *core.Program {
	t.Helper()
	p, err := resolve.Load("../conformance/models.qnt")
	if err != nil {
		t.Fatal(err)
	}
	program, err := conformance.Program(p, name, properties...)
	if err != nil {
		t.Fatal(err)
	}
	return program
}

func forModels(t *testing.T, test func(t *testing.T, p *core.Program, properties []int)) {
	for name, properties := range models(t) {
		t.Run(name, func(t *testing.T) {
			test(t, load(t, name, properties...), conformance.Conditions(0, len(properties)))
		})
	}
}

func text(s []value.Value) string { return fmt.Sprint(s) }

// found is a state that the simple search has found, and the first way there.
type found struct {
	state  exec.State
	before *found
}

// way returns the states on the way, as texts.
func (f *found) way() (out []string) {
	for ; f != nil; f = f.before {
		out = append(out, text(f.state))
	}
	slices.Reverse(out)
	return out
}

// reference is a search that is as simple as possible. It returns the depth of each
// state, the states after each one, and all states in the order of the spec.
func reference(t *testing.T, p *core.Program) (depth map[string]int, next map[string]map[string]bool, states []found) {
	t.Helper()
	m, err := exec.New(p, exec.Options{Off: exec.All})
	if err != nil {
		t.Fatal(err)
	}
	w := m.Worker(new(atomic.Bool))
	depth, next = map[string]int{}, map[string]map[string]bool{}
	after := func(action int, s exec.State) []exec.State {
		var out []exec.State
		for _, b := range m.Branches(action) {
			if err := w.Next(b, s, func(n exec.State) { out = append(out, slices.Clone(n)) }); err != nil {
				t.Fatal(err)
			}
		}
		return out
	}
	add := func(before *found, d int, ss []exec.State) {
		for _, s := range ss {
			if _, ok := depth[text(s)]; !ok {
				depth[text(s)] = d
				states = append(states, found{s, before})
			}
		}
	}
	add(nil, 0, after(Init, nil))
	for i := 0; i < len(states); i++ {
		f := states[i]
		ns := after(Step, f.state)
		next[text(f.state)] = map[string]bool{}
		for _, n := range ns {
			next[text(f.state)][text(n)] = true
		}
		add(&f, depth[text(f.state)]+1, ns)
	}
	return depth, next, states
}

func TestSearchAgainstReference(t *testing.T) {
	forModels(t, func(t *testing.T, p *core.Program, properties []int) {
		depth, next, states := reference(t, p)
		m, err := exec.New(p, exec.Options{})
		if err != nil {
			t.Fatal(err)
		}
		// first has the depth of the first state in which each property is true, and way the first way there.
		first, way := map[int]int{}, map[int][]string{}
		w := m.Worker(new(atomic.Bool))
		for _, f := range states {
			for _, c := range properties {
				ok, err := w.Holds(c, f.state)
				if err != nil {
					t.Fatal(err)
				}
				if d, seen := first[c]; ok && (!seen || depth[text(f.state)] < d) {
					first[c], way[c] = depth[text(f.state)], f.way()
				}
			}
		}

		r, err := Run(t.Context(), p, Options{Observations: properties, traceReached: true})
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
				t.Errorf("%d: the trace has %d steps, want %d", name, len(trace.States)-1, first[name])
			}
			if !slices.EqualFunc(trace.States, way[name], func(s []value.Value, name string) bool { return text(s) == name }) {
				t.Errorf("%d: the trace is %v, want %v", name, trace.States, way[name])
			}
			if depth[text(trace.States[0])] != 0 {
				t.Errorf("%d: the trace starts with %v", name, trace.States[0])
			}
			for i, s := range trace.States[1:] {
				if !next[text(trace.States[i])][text(s)] {
					t.Errorf("%d: no step leads from %v to %v", name, trace.States[i], s)
				}
			}
		}
	})
}

// TestSameResult checks that neither the workers nor the skipping of branches change a
// result, including its traces.
func TestSameResult(t *testing.T) {
	forModels(t, func(t *testing.T, p *core.Program, properties []int) {
		for _, asInvariants := range []bool{false, true} {
			o := Options{Workers: 1, noSkip: true, traceReached: true}
			if asInvariants {
				o.Invariants = properties
			} else {
				o.Observations = properties
			}
			want, err := Run(t.Context(), p, o)
			if err != nil {
				t.Fatal(err)
			}
			for i := range 20 {
				o.Workers, o.noSkip, o.off = 1+i%8, i%5 == 0, exec.Optimization(i)
				got, err := Run(t.Context(), p, o)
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
	m, err := exec.New(load(t, "ghosts_model"), exec.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var reads [][]string
	for _, b := range m.Branches(Step) {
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

// TestRuns counts how often each branch runs, since this does not show in a result. No branch runs twice on the same values, however many workers there are.
func TestRuns(t *testing.T) {
	forModels(t, func(t *testing.T, p *core.Program, _ []int) {
		for _, o := range []Options{{Workers: 1}, {Workers: 5}, {Workers: 3, noSkip: true}} {
			s, r, err := runSearch(t.Context(), p, o, nil)
			if err != nil {
				t.Fatal(err)
			}
			rows := checkRuns(t, s.states, s.states.runs)
			for i, b := range s.step {
				different := map[string]bool{}
				for name := range rows {
					var key []string
					for v, n := range strings.Fields(strings.Trim(name, "[]")) {
						if slices.Contains(b.Reads, v) {
							key = append(key, n)
						}
					}
					different[strings.Join(key, " ")] = true
				}
				want, got := len(different), 0
				if o.noSkip {
					want = r.States
				}
				for _, w := range s.workers {
					got += w.ran[i]
				}
				if got != want {
					t.Errorf("%+v: branch %d, which reads %v, ran %d times in %d states, want %d", o, i, b.Reads, got, r.States, want)
				}
			}
		}
	})
}

func TestLimits(t *testing.T) {
	p := load(t, "choices_model")
	o := Options{}

	limited := o
	limited.MaxStates = 20
	r, err := Run(t.Context(), p, limited)
	if err != nil {
		t.Fatal(err)
	}
	if r.Complete || r.States <= 20 || r.States > 40+runtime.GOMAXPROCS(0) {
		t.Errorf("%d states, complete %v", r.States, r.Complete)
	}

	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := Run(ctx, p, o); !errors.Is(err, context.Canceled) {
		t.Errorf("got %v after the cancellation", err)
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
	forModels(t, func(t *testing.T, p *core.Program, properties []int) {
		for _, asInvariants := range []bool{false, true} {
			o := Options{}
			if asInvariants {
				o.Invariants = properties
			} else {
				o.Observations = properties
			}
			want, err := Run(t.Context(), p, o)
			if err != nil {
				t.Fatal(err)
			}
			for _, limits := range [][2]int{{1 << 24, 0}, {2, 0}, {2, 1}, {3, 0}, {5, 5}, {10, 2}} {
				undo := value.SetLimits(limits[0], limits[1])
				// The workers remember values on their own, so their number matters here.
				o.Workers = answered % 2
				got, err := Run(t.Context(), p, o)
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

// TestDescribedSetsStayDescribed checks that the elements of a set that a definition returns are not listed at each call, if the spec only asks whether something is in it.
func TestDescribedSetsStayDescribed(t *testing.T) {
	for name, src := range map[string]string{
		// 1.to(n) is no set with a hash, so there is no memo.
		"argument without a hash": `
  pure def some(sent: Set[int], turn: int): Set[Set[int]] = if (sent.exists(i => i > turn)) sent.powerset() else sent.filter(i => i <= turn).powerset()
  action init = all { n' = 12, turn' = 0 }
  val fine = Set(1).in(some(1.to(n), turn % 8 + 2))`,
		// Each call has other arguments, so the memo is given up.
		"memo without use": `
  pure def some(t: int, l: int): Set[int] = if (Set(1, 2, 3).exists(h => l + h > t)) t.to(t + 100) else t.to(t + 500)
  action init = all { n' = 0, turn' = 5 }
  val fine = (turn + 50).in(some(turn, n))`,
	} {
		p, err := program(t, "module main { var n: int var turn: int "+src+"\n action step = all { turn < 40000, n' = n, turn' = turn + 1 } }", "fine")
		if err != nil {
			t.Fatal(err)
		}
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		if r, err := Run(t.Context(), p, Options{Invariants: []int{2}, Workers: 1}); err != nil || r.Violated[2] != nil {
			t.Fatalf("%s: got %+v, error %v", name, r, err)
		}
		runtime.ReadMemStats(&after)
		// This has room for the calls until the memo is given up. With the elements at each call, it would be four times as much and more.
		t.Log(name, (after.TotalAlloc-before.TotalAlloc)>>20)
		if n := after.TotalAlloc - before.TotalAlloc; n > 300<<20 {
			t.Errorf("%s: it took %d MB", name, n>>20)
		}
	}
}

// TestPlaceAfterMemo checks that a mistake has its place in the source, and always the same text, also if a worker has given up the memo of a definition by then.
func TestPlaceAfterMemo(t *testing.T) {
	const head = `module main { var n: int var x: int var votes: Set[int] -> int
  pure def some(from: int, l: int): Set[int] = if (Set(1, 2, 3).exists(h => l + h > from)) from.to(from + 1) else from.to(from + 2)
  action wait = all { some(n * 1000 + x, 0).size() > 1, n' = n + 1, x' = x, votes' = votes }
  action init = { nondet i = 0.to(999).oneOf() all { n' = 0, x' = i, votes' = Map() } } `
	// The worker must have called the definition often, with other arguments each time.
	const key, at = "some(n * 1000 + x, 0)", "n == 40 and x == 7"
	for name, src := range map[string]string{
		"get in a step": "action step = any { wait, all { " + at + ", votes.get(" + key + ") == 0, wait } }",
		"set in a step": "action step = any { wait, all { " + at + ", votes.set(" + key + ", 1) != votes, wait } }",
		// There is no definition here, so nothing but the message itself can list the key.
		"get without a memo": "action step = any { wait, all { " + at + ", val k = 1.to(2).fold(n, (s, i) => s) * 1000 + x votes.get(k.to(k + 2)) == 0, wait } }",
		// The message does not list a set of so many maps, and says how the worker has got the set in it.
		"a large key":       "action step = any { wait, all { " + at + ", Map(Set(Map(1 -> 1)) -> 0).get(1.to(9).setOfMaps(" + key + ")) == 0, wait } }",
		"get in a property": "action step = all { n < 50, wait } val fine = (" + at + ") implies votes.get(" + key + ") == 0",
		"set in a property": "action step = all { n < 50, wait } val fine = (" + at + ") implies votes.set(" + key + ", 1) != votes",
	} {
		var properties []string
		o := Options{}
		if strings.Contains(name, "property") {
			properties, o.Invariants = []string{"fine"}, []int{2}
		}
		p, err := program(t, head+src+" }", properties...)
		if err != nil {
			t.Fatal(err)
		}
		for _, o.Workers = range []int{1, 2, 8} {
			_, err := Run(t.Context(), p, o)
			var m *exec.Mistake
			if !errors.As(err, &m) || m.Pos.File == nil || !strings.Contains(fmt.Sprint(err), "Set(40007, 40008, 40009)") {
				t.Errorf("%s, %d workers: got %v", name, o.Workers, err)
			}
		}
	}
}
