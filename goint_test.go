package goint

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/specgen"
)

// load loads a spec from memory.
func load(t *testing.T, files map[string]string, s Spec) *Model {
	t.Helper()
	m, err := Load(from(files, s))
	if err != nil {
		t.Fatal(err)
	}
	return m
}

func from(files map[string]string, s Spec) Spec {
	s.File = "main.qnt"
	s.ReadFile = func(path string) ([]byte, error) {
		if text, ok := files[path]; ok {
			return []byte(text), nil
		}
		return nil, fs.ErrNotExist
	}
	return s
}

// show returns a trace in short.
func show(t *testing.T, tr *Trace, variable string) string {
	t.Helper()
	if tr == nil {
		return "none"
	}
	if len(tr.Steps) != len(tr.States) {
		t.Errorf("there are %d steps to %d states", len(tr.Steps), len(tr.States))
	}
	var out []string
	for i, s := range tr.States {
		v, err := s.Value(variable)
		if err != nil {
			t.Fatal(err)
		}
		out = append(out, describe(tr.Steps[i])+" -> "+string(v))
	}
	if tr.Loop != nil {
		out = append(out, "loop to "+string(rune('0'+*tr.Loop)))
	}
	return strings.Join(out, "; ")
}

func describe(s Step) string {
	out := s.Action
	for _, ns := range [][]Named{s.Args, s.Picks} {
		out += "("
		for i, n := range ns {
			if i > 0 {
				out += ", "
			}
			out += n.String()
		}
		out += ")"
	}
	return out
}

const counter = `module main {
  /// What the counter shows.
  var n: int
  action init = n' = 0
  action add(k) = all { n + k <= 6, n' = n + k }
  action reset = n' = 0
  action step = any {
    { nondet by = Set(2, 3).oneOf() add(by) },
    all { n > 4, reset },
  }
  invariant small = n < 5
  invariant good = n >= 0
  observation five = n == 5
  temporal returns = always(eventually(n == 0))
  val wrong = Map(0 -> true, 2 -> true, 4 -> true).get(n)
}`

func TestCheck(t *testing.T) {
	files := map[string]string{"main.qnt": counter}
	r, err := load(t, files, Spec{Invariants: []string{"good", "small"}, Observations: []string{"five", "n > 9"}}).Check(t.Context(), CheckOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Violations) != 1 || r.Violations[0].Property != "small" || r.Complete || r.Limit != NoLimit {
		t.Fatalf("got %+v", r)
	}
	trace := show(t, r.Violations[0].Trace, "n")
	if want := `()() -> {"#bigint":"0"}; add(k = 2)(by = 2) -> {"#bigint":"2"}; add(k = 3)(by = 3) -> {"#bigint":"5"}`; trace != want {
		t.Errorf("got the trace\n%s\nwant\n%s", trace, want)
	}

	m := load(t, files, Spec{Invariants: []string{"good"}, Observations: []string{"five", "n > 9"}, Temporal: []string{"returns"}})
	if r, err = m.Check(t.Context(), CheckOptions{}); err != nil {
		t.Fatal(err)
	}
	// Without fairness, the last state can stay as it is.
	if !r.Complete || r.States != 6 || r.Steps != 2 || r.Stuck || len(r.Observed) != 1 || r.Observed[0].Property != "five" || r.Observed[0].Trace != nil ||
		len(r.Violations) != 1 || r.Violations[0].Property != "returns" || r.Violations[0].Trace.Loop == nil {
		t.Errorf("got %+v", r)
	}
	if r, err = m.Check(t.Context(), CheckOptions{MaxSteps: 1}); err != nil || r.Complete || r.Limit != StepsLimit || r.Steps != 1 || !slices.Equal(r.Undecided, []string{"returns"}) {
		t.Errorf("with a limit on the steps: %+v, %v", r, err)
	}
	if r, err = m.Check(t.Context(), CheckOptions{MaxStates: 1}); err != nil || r.Complete || r.Limit != StatesLimit {
		t.Errorf("with a limit on the states: %+v, %v", r, err)
	}
	if r, err = m.Check(t.Context(), CheckOptions{StopWhenObserved: true}); err != nil || len(r.Observed) != 1 || !strings.HasSuffix(show(t, r.Observed[0].Trace, "n"), `{"#bigint":"5"}`) {
		t.Errorf("with an observation: %+v, %v", r, err)
	}

	stuck := load(t, map[string]string{"main.qnt": "module main { var n: int action init = n' = 0 action step = all { n > 0, n' = 1 } }"}, Spec{})
	if r, err = stuck.Check(t.Context(), CheckOptions{MaxSteps: 5}); err != nil || !r.Stuck || !r.Complete || r.States != 1 {
		t.Errorf("without a step: %+v, %v", r, err)
	}
}

func TestSimulate(t *testing.T) {
	files := map[string]string{"main.qnt": counter}
	m := load(t, files, Spec{Invariants: []string{"good", "small"}, Observations: []string{"five"}})
	r, err := m.Simulate(t.Context(), SimulateOptions{Seed: 1, MaxSteps: 9, Samples: 50})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(r.Violated, []string{"small"}) || r.Trace == nil || r.Traces != nil {
		t.Fatalf("got %+v", r)
	}
	again, err := m.Simulate(t.Context(), SimulateOptions{Seed: r.Seed, MaxSteps: 9, Samples: 1})
	if err != nil || show(t, again.Trace, "n") != show(t, r.Trace, "n") {
		t.Errorf("the seed does not repeat the trace: %+v, %v", again, err)
	}

	m = load(t, files, Spec{Invariants: []string{"good"}, Observations: []string{"five", "n > 9"}})
	r, err = m.Simulate(t.Context(), SimulateOptions{Seed: 1, MaxSteps: 9, Samples: 50, Traces: 3})
	if err != nil || r.Trace != nil || len(r.Traces) != 3 || len(r.Traces[0].States) != 10 || r.Samples != 50 || !slices.Equal(r.Observed, []string{"five"}) {
		t.Errorf("got %+v, %v", r, err)
	}
	r, err = m.Simulate(t.Context(), SimulateOptions{Seed: 1, MaxSteps: 9, StopWhenObserved: true})
	if err != nil || r.Trace == nil || !slices.Equal(r.Observed, []string{"five"}) {
		t.Errorf("with an observation: %+v, %v", r, err)
	}
}

func TestMistakes(t *testing.T) {
	_, err := Load(from(map[string]string{"main.qnt": "module main {\n  var n: int\n  action init = n' = true\n  action step = m' = 1\n}"}, Spec{}))
	var ms Mistakes
	if !errors.As(err, &ms) || ms[0].Pos.Line != 4 || ms[0].Code == "" {
		t.Errorf("got %#v", err)
	}
	if _, err = Load(from(nil, Spec{})); !errors.Is(err, fs.ErrNotExist) {
		t.Errorf("without a file: %v", err)
	}
	if _, err = Load(from(map[string]string{"main.qnt": counter}, Spec{Invariants: []string{"missing"}})); !errors.As(err, &ms) {
		t.Errorf("with an invariant that is not there: %v", err)
	}

	m := load(t, map[string]string{"main.qnt": counter}, Spec{Invariants: []string{"wrong"}})
	_, checked := m.Check(t.Context(), CheckOptions{})
	r, simulated := m.Simulate(t.Context(), SimulateOptions{MaxSteps: 9})
	if r == nil || r.Trace == nil {
		t.Error("there is no seed to repeat the mistake")
	}
	for _, err := range []error{checked, simulated} {
		var e *RunError
		if !errors.As(err, &e) || e.Property != "wrong" || e.Code != "QNT507" || e.Pos.Line != 15 || len(e.Trace.States) < 2 {
			t.Errorf("got %#v", err)
		}
	}

	m = load(t, map[string]string{"main.qnt": "module main { var n: int action init = n' = 0 action step = n' = 1 / n }"}, Spec{})
	for _, err := range m.Next(t.Context(), nil) {
		if err != nil {
			t.Error(err)
		}
	}
	_, err = m.Check(t.Context(), CheckOptions{})
	var e *RunError
	if !errors.As(err, &e) || e.Property != "" {
		t.Errorf("a mistake in the step: %v", err)
	}
	n := 0
	for w, err := range m.Next(t.Context(), e.Trace.States[0]) {
		if n++; !errors.As(err, &e) || w.To != nil {
			t.Errorf("Next gives %v, %v", w, err)
		}
	}
	if n != 1 {
		t.Errorf("Next gives %d ways", n)
	}
}

func TestTypecheck(t *testing.T) {
	library := from(map[string]string{"main.qnt": `module main { import other.* from "other" val a = b + 1 } module more { val c = 1 }`, "other.qnt": "module other { val b = 1 }"}, Spec{})
	if err := Typecheck(library); err != nil {
		t.Error(err)
	}
	var ms Mistakes
	if err := Typecheck(from(map[string]string{"main.qnt": "module main { val a = 1 }\nmodule more { val b = 1 + true }"}, Spec{})); !errors.As(err, &ms) || len(ms) != 1 || ms[0].Pos.Line != 2 {
		t.Errorf("got %v", err)
	}
	if err := Typecheck(from(nil, Spec{})); !errors.Is(err, fs.ErrNotExist) {
		t.Errorf("without a file: %v", err)
	}
}

func TestContext(t *testing.T) {
	m := load(t, map[string]string{"main.qnt": "module main { var n: int action init = n' = 0 action step = { nondet k = 1.to(1000000000).oneOf() n' = n + k } }"}, Spec{})
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	var start *State
	for w, err := range m.Next(ctx, nil) {
		if err != nil {
			t.Fatal(err)
		}
		start = w.To
	}
	for range m.Next(ctx, start) {
		// The sequence must end here, and not after a billion more.
		break
	}
	n := 0
	var last error
	for _, err := range m.Next(ctx, start) {
		if n++; n == 10 {
			cancel()
		}
		last = err
	}
	if !errors.Is(last, context.Canceled) {
		t.Errorf("got %v after %d ways", last, n)
	}
	if _, err := m.Check(ctx, CheckOptions{}); !errors.Is(err, context.Canceled) {
		t.Errorf("Check returns %v", err)
	}
	if _, err := m.Simulate(ctx, SimulateOptions{}); !errors.Is(err, context.Canceled) {
		t.Errorf("Simulate returns %v", err)
	}
}

func TestOutline(t *testing.T) {
	m := load(t, map[string]string{"main.qnt": `module part {
  const N: int
  type Mode = On | Off(int)
  type Item = { mode: Mode, every: Set[int] }
  var thing: Item
  action start = thing' = { mode: On, every: Set(N) }
  action turn = { nondet m = 1.to(N).oneOf() thing' = thing.with("mode", Off(m)) }
}
module main {
  import part(N = 2) as p
  type Names = str -> List[(int, bool)]
  type Alone
  // not a doc
  /// Who is there.
  var names: Names
  action init = all { p::start, names' = Map() }
  action keep = names' = names
  action step = any { all { p::turn, keep }, all { names.keys() != Set(), p::thing' = p::thing, names' = Map() } }
  /// It stays so.
  invariant empty = names == Map()
}`}, Spec{Module: "main"})
	o, err := m.Outline()
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, v := range o.Vars {
		got = append(got, v.Name+": "+v.Type.String()+" "+v.Type.Kind)
	}
	for _, d := range o.Types {
		got = append(got, d.Qualifier+" "+d.Name+" "+d.Type.Kind+" "+d.Type.Name)
	}
	for _, d := range o.Definitions {
		if !strings.Contains(d.Name, "::") {
			got = append(got, d.Qualifier+" "+d.Name+": "+d.Type.String()+" "+d.Pos.String()+" "+strings.TrimSpace(d.Doc))
		}
	}
	for _, a := range o.Actions {
		s := "step " + a.Name
		for _, p := range a.Picks {
			s += " " + p.Name + ": " + p.Type.String()
		}
		if a.Guarded {
			s += " if"
		}
		got = append(got, s)
	}
	want := []string{
		"main::p::thing: Item rec", "names: Names fun",
		"type Names fun Names", "type Alone const Alone",
		"action init: bool main.qnt:16:3 ", "action keep: bool main.qnt:17:3 ", "action step: bool main.qnt:18:3 ", "invariant empty: bool main.qnt:20:3 It stays so.",
		"step turn m: int", "step  if",
	}
	if o.Module != "main" || !slices.Equal(got, want) {
		t.Errorf("got\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	if fields := o.Vars[0].Type.Fields; len(fields) != 2 || fields[1].Name != "mode" || fields[1].Type.Fields[0].Name != "Off" {
		t.Errorf("the fields are %+v", fields)
	}
	// All names are those of the states.
	for w, err := range m.Next(t.Context(), nil) {
		if err != nil {
			t.Fatal(err)
		}
		for _, v := range o.Vars {
			if s, err := w.To.Value(v.Name); err != nil || s == nil || !json.Valid(s) {
				t.Errorf("%s is %s, %v", v.Name, s, err)
			}
		}
		if s, err := w.To.Value("nobody"); s != nil || err != nil {
			t.Errorf("got %s, %v", s, err)
		}
	}
}

// TestSame compares the three ways to run a model. Next leads to all states that Check finds and to no others, and each step of a simulation is one that Next returns.
func TestSame(t *testing.T) {
	compared, steps := 0, 0
	for seed := range uint64(150) {
		files := specgen.NewModel(seed, specgen.Options{Depth: 2, Nested: true}).Files
		m, err := Load(from(files, Spec{}))
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		r, err := m.Check(t.Context(), CheckOptions{MaxStates: 300})
		if err != nil || !r.Complete {
			continue
		}
		o, err := m.Outline()
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		key := func(s *State) string {
			var b strings.Builder
			for _, v := range o.Vars {
				x, err := s.Value(v.Name)
				if err != nil {
					t.Fatal(err)
				}
				b.Write(x)
				b.WriteByte('\n')
			}
			return b.String()
		}
		ways := map[string]map[string]bool{}
		todo := []*State{nil}
		for len(todo) > 0 {
			s := todo[0]
			todo = todo[1:]
			at := ""
			if s != nil {
				at = key(s)
			}
			if ways[at] != nil {
				continue
			}
			ways[at] = map[string]bool{}
			for w, err := range m.Next(t.Context(), s) {
				if err != nil {
					t.Fatalf("seed %d: %v", seed, err)
				}
				if s != nil && !slices.ContainsFunc(o.Actions, func(a Action) bool {
					return a.Name == w.Action && slices.EqualFunc(a.Picks, w.Picks, func(v Variable, n Named) bool { return v.Name == n.Name })
				}) {
					t.Errorf("seed %d: the outline lacks %s", seed, describe(w.Step))
				}
				ways[at][describe(w.Step)+key(w.To)] = true
				todo = append(todo, w.To)
			}
		}
		if len(ways)-1 != r.States {
			t.Errorf("seed %d: Next leads to %d states, and Check finds %d", seed, len(ways)-1, r.States)
		}
		random, err := m.Simulate(t.Context(), SimulateOptions{Seed: seed, Samples: 5, MaxSteps: 8, Traces: 5})
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		for _, tr := range random.Traces {
			at := ""
			for i, s := range tr.States {
				to := key(s)
				if !ways[at][describe(tr.Steps[i])+to] {
					t.Errorf("seed %d: Next does not return the step %s", seed, describe(tr.Steps[i]))
				}
				at = to
				steps++
			}
		}
		compared++
	}
	if compared < 50 || steps < 500 {
		t.Errorf("only %d models with %d random steps", compared, steps)
	}
}

// TestValue checks that a value is the JSON of a trace.
func TestValue(t *testing.T) {
	m := load(t, map[string]string{"main.qnt": `module main { var v: (int, Set[str]) action init = v' = (1, Set("b", "a")) action step = v' = v }`}, Spec{})
	for w, err := range m.Next(t.Context(), nil) {
		if err != nil {
			t.Fatal(err)
		}
		b, err := w.To.Value("v")
		if err != nil {
			t.Fatal(err)
		}
		var got map[string][]any
		if err := json.Unmarshal(b, &got); err != nil || len(got["#tup"]) != 2 || string(b) != `{"#tup":[{"#bigint":"1"},{"#set":["a","b"]}]}` {
			t.Errorf("got %s, %v", b, err)
		}
	}
}

func TestViolated(t *testing.T) {
	m := load(t, map[string]string{"main.qnt": "module main { var n: int val small = n < 1 val odd = 1 / n == 1 action init = n' = 0 action step = n' = n + 1 }"}, Spec{Invariants: []string{"small"}})
	mistaken := load(t, map[string]string{"main.qnt": "module main { var n: int val odd = 1 / n == 1 action init = n' = 0 action step = n' = n + 1 }"}, Spec{Invariants: []string{"odd"}})
	for first, err := range m.Next(t.Context(), nil) {
		if got, e := m.Violated(first.To); err != nil || e != nil || got != nil {
			t.Errorf("0: %v, %v, %v", got, err, e)
		}
		if _, err := mistaken.Violated(first.To); err == nil {
			t.Error("took a state of another model")
		}
		for next, err := range m.Next(t.Context(), first.To) {
			if got, e := m.Violated(next.To); err != nil || e != nil || !slices.Equal(got, []string{"small"}) {
				t.Errorf("1: %v, %v, %v", got, err, e)
			}
		}
	}
	for first := range mistaken.Next(t.Context(), nil) {
		if _, err := mistaken.Violated(first.To); err == nil || !strings.Contains(err.Error(), "ivi") {
			t.Errorf("the division by zero gives %v", err)
		}
	}
	o, err := m.Outline()
	if err != nil {
		t.Fatal(err)
	}
	if d := o.Definitions[0]; d.End-d.Pos.Offset != len("val small = n < 1") {
		t.Errorf("definition from %d to %d", d.Pos.Offset, d.End)
	}
}

func TestConcurrentModel(t *testing.T) {
	m := load(t, map[string]string{"main.qnt": counter}, Spec{Invariants: []string{"good"}})
	for range 4 {
		t.Run("reuse", func(t *testing.T) {
			t.Parallel()
			if _, err := m.Outline(); err != nil {
				t.Fatal(err)
			}
			if _, err := m.Check(t.Context(), CheckOptions{Workers: 1}); err != nil {
				t.Fatal(err)
			}
			if _, err := m.Simulate(t.Context(), SimulateOptions{Samples: 2, MaxSteps: 3}); err != nil {
				t.Fatal(err)
			}
			for w, err := range m.Next(t.Context(), nil) {
				if err != nil {
					t.Fatal(err)
				}
				if got, err := m.Violated(w.To); err != nil || len(got) != 0 {
					t.Fatalf("initial state: %v, %v", got, err)
				}
			}
		})
	}
}

func TestNextCanceled(t *testing.T) {
	m := load(t, map[string]string{"main.qnt": counter}, Spec{})
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	calls := 0
	for way, err := range m.Next(ctx, nil) {
		calls++
		if way.To != nil || !errors.Is(err, context.Canceled) {
			t.Fatalf("got %v, %v", way, err)
		}
	}
	if calls != 1 {
		t.Fatalf("got %d results, want one cancellation", calls)
	}
}

func TestStateOwnership(t *testing.T) {
	files := map[string]string{"main.qnt": counter}
	m, other := load(t, files, Spec{}), load(t, files, Spec{})
	for first, err := range m.Next(t.Context(), nil) {
		if err != nil {
			t.Fatal(err)
		}
		for second, err := range other.Next(t.Context(), nil) {
			if err != nil {
				t.Fatal(err)
			}
			if first.To.Equal(second.To) || !first.To.Equal(first.To) {
				t.Fatal("state equality must account for the model")
			}
		}
		for way, err := range other.Next(t.Context(), first.To) {
			if err == nil || way.To != nil {
				t.Fatal("accepted a state from another model")
			}
		}
	}
}

func TestOutlineSharedTypes(t *testing.T) {
	// Each alias refers to its predecessor twice. Expanding a tree here
	// would double the size of the outline with every new alias.
	var src strings.Builder
	src.WriteString("module main { type T0 = int\n")
	for i := 1; i <= 14; i++ {
		fmt.Fprintf(&src, "type T%d = { a: T%d, b: T%d }\n", i, i-1, i-1)
	}
	src.WriteString("type P[a] = Set[a]\nvar x: int action init = x' = 0 action step = x' = x }")
	m := load(t, map[string]string{"main.qnt": src.String()}, Spec{})
	o, err := m.Outline()
	if err != nil {
		t.Fatal(err)
	}
	if len(o.Types) != 16 {
		t.Fatalf("got %d declarations", len(o.Types))
	}
	for i := 1; i <= 14; i++ {
		fields := o.Types[i].Type.Fields
		if len(fields) != 2 || fields[0].Type != o.Types[i-1].Type || fields[1].Type != fields[0].Type {
			t.Fatalf("T%d does not share its predecessor", i)
		}
	}
	if p := o.Types[15].Type; p == nil || p.Kind != SetType || len(p.Args) != 1 || p.Args[0].Kind != TypeVar || p.String() != "Set[a]" {
		t.Fatalf("generic alias: %v", p)
	}
	again, err := m.Outline()
	if err != nil {
		t.Fatal(err)
	}
	if again.Types[1].Type == o.Types[1].Type {
		t.Fatal("separate outlines share mutable types")
	}
}

func TestOutlineFullType(t *testing.T) {
	var fields []string
	for i := range 55 {
		fields = append(fields, fmt.Sprintf("field%d: int", i))
	}
	src := "module main { pure def f(r: {" + strings.Join(fields, ",") + "}): int = r.field0\n" +
		"var x: int action init = x' = 0 action step = x' = x }"
	o, err := load(t, map[string]string{"main.qnt": src}, Spec{}).Outline()
	if err != nil {
		t.Fatal(err)
	}
	if got := o.Definitions[0].Type.String(); strings.Count(got, ": int") != len(fields) || !strings.HasSuffix(got, "=> int") {
		t.Fatalf("truncated type: %s", got)
	}
}

func TestTemporalErrorAfterSearch(t *testing.T) {
	src := "module main { var n: int action init = n' = 0 action step = n' = n temporal test = always(1 / n > 0) }"
	m := load(t, map[string]string{"main.qnt": src}, Spec{Temporal: []string{"test"}})
	r, err := m.Check(t.Context(), CheckOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if !r.Complete || r.FullyChecked() || len(r.Errors) != 1 || r.Errors[0].Property != "test" || r.Errors[0].Code != "QNT503" {
		t.Fatalf("got %+v", r)
	}
}

func TestFairnessWarnings(t *testing.T) {
	// As in the CLI tests, inject the answers to avoid exhausting memory.
	m := &Model{properties: []string{"p", "q"}, temporal: []int{2, 3}}
	r := m.checkResult(&check.Result{Complete: true, Temporal: map[int]*check.Answer{
		2: {Unclear: true}, 3: {Unclear: true, Limit: check.HeapLimit},
	}})
	want := []FairnessWarning{{Property: "p", Limit: NoLimit}, {Property: "q", Limit: MemoryLimit}}
	if r.FullyChecked() || len(r.Undecided) != 0 || !slices.Equal(r.UncheckedFairness, want) {
		t.Fatalf("got %+v", r)
	}
}

func TestLoopStep(t *testing.T) {
	const src = `module main {
		var x: int
		action init = x' = 0
		action up = all { x < 3, x' = x + 1 }
		action reset(i) = all { x == 3, x' = i }
		action step = any { up, reset(0) }
		temporal fair = weakFair(up, x) and weakFair(reset(0), x)
	}`
	m := load(t, map[string]string{"main.qnt": src}, Spec{Temporal: []string{"fair implies eventually(x == 4)", "eventually(x == 3)"}})
	r, err := m.Check(t.Context(), CheckOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if !r.FullyChecked() || len(r.Violations) != 2 {
		t.Fatalf("got %+v", r)
	}
	tr := r.Violations[0].Trace
	if tr.Loop == nil || *tr.Loop != 0 || tr.LoopStep == nil || describe(*tr.LoopStep) != "reset(i = 0)()" || len(tr.Steps) != len(tr.States) {
		t.Fatalf("loop closing step: %+v", tr)
	}
	if stay := r.Violations[1].Trace; stay.Loop == nil || stay.LoopStep != nil {
		t.Fatalf("expected stuttering: %+v", stay)
	}
}

func TestObservedBeforeViolation(t *testing.T) {
	src := "module main { var x: int action init = x' = 0 action step = x' = x + 1 }"
	m := load(t, map[string]string{"main.qnt": src}, Spec{Invariants: []string{"x < 1"}, Observations: []string{"x == 0", "x == 1"}})
	r, err := m.Simulate(t.Context(), SimulateOptions{Samples: 1, MaxSteps: 1})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(r.Observed, []string{"x == 0"}) || !slices.Equal(r.Violated, []string{"x < 1"}) {
		t.Fatalf("got %+v", r)
	}
}

func TestUnwrapMistakes(t *testing.T) {
	_, err := Load(from(map[string]string{"main.qnt": "module main { val n = missing }"}, Spec{}))
	var all Mistakes
	var first *Mistake
	if !errors.As(err, &all) || len(all) == 0 || !errors.As(err, &first) || first != all[0] {
		t.Fatalf("cannot retrieve source diagnostic from %v", err)
	}
}
