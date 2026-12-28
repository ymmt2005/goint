package exec

import (
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// Package conformance compares the evaluator with Quint, TLC and package reference, with each optimization on and off. These tests have what needs the inside of this package.

// valuesOf makes a program whose conditions are the values of definitions, of any type.
func valuesOf(t *testing.T, p *resolve.Program, main *resolve.Module, names []string) *core.Program {
	t.Helper()
	program, err := compile.Values(p, main, nil, names)
	if err != nil {
		t.Fatal(err)
	}
	return program
}

// source compiles the module main of a text, and returns the values of its definitions.
func source(t *testing.T, text string, names ...string) *Model {
	t.Helper()
	p, main, err := specgen.Load(map[string]string{"main.qnt": "module main {\n" + text + "\n}"})
	if err != nil {
		t.Fatal(err)
	}
	m, err := New(valuesOf(t, p, main, names), Options{})
	if err != nil {
		t.Fatal(err)
	}
	return m
}

func setMemo(t *testing.T, weight int, mask uint64) {
	w, m := memoWeight, memoMask
	memoWeight, memoMask = weight, mask
	t.Cleanup(func() { memoWeight, memoMask = w, m })
}

func panics(t *testing.T, want string, f func()) {
	t.Helper()
	defer func() {
		if r := recover(); r == nil || !strings.Contains(fmt.Sprint(r), want) {
			t.Errorf("got the panic %v, want %q", r, want)
		}
	}()
	f()
}

// TestMemoSettings evaluates random definitions with a memo for each, also if many calls have the same hash. The results must be those without any optimization.
func TestMemoSettings(t *testing.T) {
	hits, explainerHits, mistakes := 0, 0, 0
	for seed := range uint64(30) {
		v := specgen.NewLibrary(seed, 25, 3)
		if seed%2 == 0 {
			v = specgen.NewValues(seed, 25, 4, seed%4 == 0)
		}
		p, main, err := specgen.Load(map[string]string{"main.qnt": v.Text})
		if err != nil {
			t.Fatal(err)
		}
		results := func(off Optimization, runs bool) []string {
			m, err := New(valuesOf(t, p, main, v.Names), Options{Off: off, Runs: runs})
			if err != nil {
				t.Fatal(err)
			}
			w := m.Worker(new(atomic.Bool))
			// The variables have no value here, so reading one is a mistake.
			state := make(State, len(m.Vars))
			var out []string
			// The second time, the memos have results.
			for range 2 {
				for i := range v.Names {
					v, err := w.Eval(i, state)
					if err == nil {
						v = value.Settle(v)
					}
					out = append(out, fmt.Sprint(v, codeOf(err)))
				}
			}
			for _, m := range w.memos {
				hits += m.hits
			}
			return out
		}
		// An explainer finds the same mistakes at the same places, with the same calls around them.
		explained := func(off Optimization) []string {
			m, err := New(valuesOf(t, p, main, v.Names), Options{Off: off, Explain: true})
			if err != nil {
				t.Fatal(err)
			}
			x := m.Explainer(new(atomic.Bool))
			var out []string
			for range 2 {
				for i := range v.Names {
					x.w.notes = x.w.notes[:0]
					v, err := x.w.Eval(i, make(State, len(m.Vars)))
					if m := (*Mistake)(nil); errors.As(err, &m) {
						mistakes++
						out = append(out, fmt.Sprint(m, m.Calls))
						continue
					}
					out = append(out, fmt.Sprint(value.Settle(v), err))
				}
			}
			for _, m := range x.w.memos {
				explainerHits += m.hits
			}
			return out
		}
		want, wantExplained := results(All, false), explained(Memos)
		for _, mask := range []uint64{^uint64(0), 3, 0} {
			t.Run(fmt.Sprint(seed, " ", mask), func(t *testing.T) {
				setMemo(t, 0, mask)
				if got := explained(0); !slices.Equal(got, wantExplained) {
					t.Errorf("the explainer:\ngot  %v\nwant %v\n%s", got, wantExplained, v.Text)
				}
				for _, off := range []Optimization{0, Constants | States} {
					for _, runs := range []bool{false, true} {
						if got := results(off, runs); !slices.Equal(got, want) {
							t.Errorf("without %b, in a run %v:\ngot  %v\nwant %v\n%s", off, runs, got, want, v.Text)
						}
					}
				}
			})
		}
	}
	if hits < 1000 || explainerHits < 100 || mistakes < 100 {
		t.Errorf("the memos helped only %d times, and those of the explainer %d times. There were %d mistakes", hits, explainerHits, mistakes)
	}
}

// TestMemosAndMessages checks that a memo does not take away messages. In Quint, each evaluation has its own.
func TestMemosAndMessages(t *testing.T) {
	setMemo(t, 0, ^uint64(0))
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
		pure def inner(k: int): int = q::debug("inner", k)
		pure def middle(k: int): int = inner(k) + 1
		pure def outer(k: int): int = middle(k) + 1
		val both = 1.to(3).map(k => outer(k * 0)).union([1, 1, 1].foldl(Set(), (s, k) => s.union(Set(outer(k))))) }`})
	if err != nil {
		t.Fatal(err)
	}
	m, err := New(valuesOf(t, p, main, []string{"both"}), Options{Explain: true})
	if err != nil {
		t.Fatal(err)
	}
	w := m.Worker(new(atomic.Bool))
	w.trace = &RunTrace{}
	if v, err := w.Eval(0, nil); err != nil || v.String() != "Set(2, 3)" || len(w.trace.Messages) != 6 {
		t.Errorf("got %v, error %v, and %d messages", v, err, len(w.trace.Messages))
	}
}

func codeOf(err error) string {
	if e := (*value.Error)(nil); errors.As(err, &e) {
		return e.Code
	}
	return fmt.Sprint(err)
}

// TestMemo checks that a memo compares the arguments, and not only their hashes, and that neither it nor a cell keeps a value that depends on the state. The compiler must not
// ask for that, so this changes what it made.
func TestMemo(t *testing.T) {
	setMemo(t, 0, 0)
	m := source(t, `var x: int
  pure def f(p) = p + 1
  val a = 10 * f(x) + f(x + 1)
  val b = x
  val c = f(x)`, "a", "b", "c")
	w := m.Worker(new(atomic.Bool))
	one := value.Value(value.Int(1))
	if v, err := w.Eval(0, State{one}); err != nil || v.String() != "23" {
		t.Errorf("got %v (%v)", v, err)
	}
	read := m.conditions[1].value.run
	for f, fn := range m.compiler.functions {
		if f.Name == "f" {
			fn.value.run = read
		}
	}
	panics(t, "depends on the state", func() { _, _ = w.Eval(2, State{value.Int(5)}) })
	panics(t, "depends on the state", func() { new(cell).get(w, nil, read) })
}

// TestTotalOperators checks that no expression fails which goint takes for one that cannot. exists and forall stop early for these.
func TestTotalOperators(t *testing.T) {
	p, err := resolve.Load("../conformance/operators.qnt")
	if err != nil {
		t.Fatal(err)
	}
	main, err := p.Main("operators")
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, d := range main.Decls {
		if d.Kind == syntax.OpDef && strings.HasPrefix(d.Name, "c_") {
			names = append(names, d.Name)
		}
	}
	m, err := New(valuesOf(t, p, main, names), Options{})
	if err != nil {
		t.Fatal(err)
	}
	failed := 0
	w := m.Worker(new(atomic.Bool))
	for i, name := range names {
		if _, err := w.Eval(i, nil); err != nil {
			failed++
			// The first exception in the comment of total.
			if !m.conditions[i].value.partial && !strings.HasPrefix(name, "c_huge_") {
				t.Errorf("%s: goint takes it for something that cannot fail, but %v", name, err)
			}
		}
	}
	if failed < 40 {
		t.Errorf("only %d cases fail, so this proves little", failed)
	}
}

// TestWrongAssignments has what package lower refuses. Without it, only this keeps a wrong next state out.
func TestWrongAssignments(t *testing.T) {
	x, y := &core.Var{Name: "x"}, &core.Var{Name: "y", Index: 1}
	set := func(v *core.Var, i int) core.Action { return &core.Assign{Var: v, Is: &core.Lit{Is: value.Int(i)}} }
	for _, c := range []struct {
		title     string
		parts     []core.Action
		want, run string
	}{
		{"right", []core.Action{set(x, 1), set(y, 1)}, "", ""},
		// In a run, that is a mistake only if something reads the variable.
		{"one is missing", []core.Action{set(x, 1)}, "Variable y not set", ""},
		{"twice", []core.Action{set(x, 1), set(x, 1), set(y, 1)}, "Variable x is assigned twice", "Variable x is assigned twice"},
	} {
		p := &core.Program{Vars: []*core.Var{x, y}, Conditions: []*core.Func{{Name: "step", Action: &core.All{Parts: c.parts}}}}
		check := func(where, want string, err error) {
			if (err == nil) != (want == "") || err != nil && !strings.Contains(err.Error(), want) {
				t.Errorf("%s in %s: got %v, want %q", c.title, where, err, want)
			}
		}
		m, err := New(p, Options{})
		if err != nil {
			t.Fatal(err)
		}
		check("a search", c.want, m.Worker(new(atomic.Bool)).Next(m.Branches(0)[0], State{value.Int(1), value.Int(1)}, func(State) {}))
		if m, err = New(p, Options{Runs: true}); err != nil {
			t.Fatal(err)
		}
		r := m.Runner(new(atomic.Bool))
		r.Begin(1)
		_, err = r.Do(0)
		check("a run", c.run, err)
	}
}

// TestReadsAreChecked plants a mistake into the analysis of a branch. The search would skip states wrongly, so Next must notice.
func TestReadsAreChecked(t *testing.T) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": "module main { var x: int var y: int action step = all { x' = y, y' = 1 } }"})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	m, err := New(program, Options{})
	if err != nil {
		t.Fatal(err)
	}
	b := m.Branches(0)[0]
	if !slices.Equal(b.Reads, []int{slices.Index(m.Vars, "y")}) {
		t.Fatalf("the branch reads %v", b.Reads)
	}
	b.Reads = nil
	panics(t, "reads y", func() { _ = m.Worker(new(atomic.Bool)).Next(b, State{value.Int(1), value.Int(1)}, func(State) {}) })
}

// TestBits compares the methods with those of a map. Each must also leave its set as it was, since many expressions share one.
func TestBits(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	type both struct {
		is   bits
		want map[int]bool
	}
	check := func(b both, what string) {
		t.Helper()
		got := slices.Collect(b.is.all())
		if want := slices.Sorted(maps.Keys(b.want)); !slices.Equal(got, want) {
			t.Fatalf("%s: got %v, want %v", what, got, want)
		}
		if b.is.empty() != (len(b.want) == 0) {
			t.Fatalf("%s: %v is empty: %v", what, got, b.is.empty())
		}
	}
	sets := []both{{nil, map[int]bool{}}}
	for range 3000 {
		a, b, n, m := sets[r.IntN(len(sets))], sets[r.IntN(len(sets))], r.IntN(200), r.IntN(200)
		with, without, union := maps.Clone(a.want), maps.Clone(a.want), maps.Clone(a.want)
		with[n] = true
		delete(without, n)
		delete(without, m)
		maps.Copy(union, b.want)
		for what, c := range map[string]both{"with": {a.is.with(n), with}, "without": {a.is.without(n, m), without}, "union": {a.is.union(b.is), union}} {
			check(c, what)
			check(a, "before "+what)
			check(b, "beside "+what)
			if len(sets) < 60 {
				sets = append(sets, c)
			} else {
				sets[1+r.IntN(len(sets)-1)] = c
			}
		}
	}
}

// TestStack evaluates calls on a stack that is too small for them. The result must be the same.
func TestStack(t *testing.T) {
	const text = `
  pure def low(a, b) = { val c = a + b val d = c * 2 c + d }
  pure def high(a) = { val s = 1.to(a) s.fold(low(a, 1), (x, y) => low(x, y) % 1000) }
  pure def total(s) = s.fold(0, (x, y) => low(x, y) % 1000)
  val direct = low(1, 2) + low(low(1, 2), 3) + total(1.to(4))
  val loops = 1.to(30).map(i => high(i % 7) + low(i, high(3)))
  val totals = 1.to(100).map(i => total(1.to(i % 5)) + low(total(1.to(3)), i))
  val described = 1.to(3).map(i => { val s = 1.to(i) low(total(s), size(s.map(x => high(x)))) })`
	for _, weight := range []int{0, 16, 1 << 30} {
		setMemo(t, weight, ^uint64(0))
		var want []string
		for _, size := range []int{stackSize, 0, 1, 2, 3, 5, 8, 13, 21} {
			// A model keeps what is constant, so each size needs its own.
			m := source(t, text, "direct", "loops", "totals", "described")
			w := m.Worker(new(atomic.Bool))
			w.stack = make(frame, size)
			for i := range m.conditions {
				v, err := w.Eval(i, nil)
				if err != nil {
					t.Fatal(err)
				}
				if size == stackSize {
					want = append(want, v.String())
				} else if v.String() != want[i] {
					t.Errorf("a stack of %d: got %v, want %s", size, v, want[i])
				}
			}
			// Each call gives its slots back, also in a loop. Otherwise, a long loop would need the heap for each call.
			used := len(w.stack)
			for used > 0 && w.stack[used-1] == nil {
				used--
			}
			if size == stackSize && (used < 10 || used > 40) {
				t.Errorf("the calls used %d values of the stack", used)
			}
		}
	}
}

// TestCallbacks checks operators that are arguments inside others of them: each one needs its own place, and gives it back, also after a mistake.
func TestCallbacks(t *testing.T) {
	setMemo(t, 1<<30, 0)
	m := source(t, `
  pure def sum(s, f) = s.fold(0, (x, y) => x + f(y))
  pure def deep(n) = 1.to(n).map(a => sum(1.to(a), b => [b, a].foldl(0, (x, y) => x * 10 + y) + 1.to(b).filter(c => 1.to(c).map(d => d * a).contains(6)).size()))
  val nested = 1.to(4).map(n => (n, deep(n)))
  val changed = Set(1, 2).mapBy(k => k * 10).setBy(2, old => old + sum(1.to(3), z => z * old))
  val several = List(3, 1, 2).foldr(List(), (x, l) => l.append(sum(1.to(x), y => y * y)))
  val wrong = 1.to(3).map(a => sum(1.to(a), b => 1.to(b).map(c => 6 / (3 - c)).size()))
  val after = 1.to(3).map(a => sum(1.to(a), b => b))`, "nested", "changed", "several", "wrong", "after")
	w := m.Worker(new(atomic.Bool))
	want := []string{
		// Quint says the same.
		"Set((1, Set(11)), (2, Set(11, 34)), (3, Set(11, 34, 72)), (4, Set(11, 34, 72, 116)))",
		"Map(1 -> 10, 2 -> 140)",
		"[5, 1, 14]",
		"",
		"Set(1, 3, 6)",
	}
	for range 3 {
		for i := range m.conditions {
			v, err := w.Eval(i, nil)
			if want[i] == "" {
				if err == nil {
					t.Errorf("%d: got %v, want a mistake", i, v)
				}
				continue
			}
			if err != nil {
				t.Fatal(err)
			}
			if v.String() != want[i] {
				t.Errorf("%d: got %v, want %s", i, v, want[i])
			}
			if w.active != 0 {
				t.Errorf("%d: %d operators are still in progress", i, w.active)
			}
		}
	}
	if n := len(w.callbacks); n < 3 || n > 5 {
		t.Errorf("there are %d callbacks", n)
	}
}
