package check

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/eval"
	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// flat returns the program of a spec, and the names of definitions in it.
func flat(t *testing.T, src, init, step string, properties ...string) (*ir.Spec, []string) {
	t.Helper()
	path := filepath.Join(t.TempDir(), "main.qnt")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	p, err := resolve.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	m, err := p.Main("main")
	if err != nil {
		t.Fatal(err)
	}
	if p, err = p.With(m, []string{init, step}, properties); err != nil {
		t.Fatal(err)
	}
	spec, names, err := p.Flatten()
	if err != nil {
		t.Fatal(err)
	}
	return spec, names
}

// runSource checks a spec with the actions init and step, and the invariant inv.
func runSource(t *testing.T, src string) (*Result, error) {
	t.Helper()
	spec, names := flat(t, src, "init", "step", "inv")
	return Run(t.Context(), spec, Options{Init: names[0], Step: names[1], Invariants: names[2:]})
}

func place(p syntax.Pos) string {
	if p.File == nil {
		return ""
	}
	line, column := p.Line()
	return fmt.Sprintf("%d:%d", line, column)
}

func events(es []eval.Event, places bool) string {
	var out []string
	for _, e := range es {
		s := strings.Repeat("  ", e.Depth) + e.String()
		if places {
			s += " at " + place(e.Pos)
		}
		out = append(out, s)
	}
	return strings.Join(out, "\n")
}

// TestSteps checks what a trace says about its last step.
func TestSteps(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		{"pick and arguments", `module main { var x: int
  action add(n, m) = x' = x + n * m
  action init = x' = 0
  action step = { nondet i = Set(1, 2, 3).oneOf()
    add(i, 10) }
  val inv = x != 30 }`, "i = 3\nadd(n = 3, m = 10)"},
		{"the branch that was taken, and not those before", `module main { var x: int
  action one = x' = x + 1
  action no = all { x > 100, x' = 7 }
  action two = x' = x + 2
  action init = x' = 0
  action step = any { one, no, two }
  val inv = x != 2 }`, "two"},
		{"nested actions", `module main { var x: int
  var y: int
  action inner(n) = x' = n
  action other = y' = y
  action outer(n) = all { inner(n + 1), other }
  action init = all { x' = 0, y' = 0 }
  action step = outer(4)
  val inv = x != 5 }`, "outer(n = 4)\n  inner(n = 5)\n  other"},
		{"a choice that did not work out", `module main { var x: int
  action init = x' = 0
  action step = { nondet i = 1.to(5).oneOf()
    nondet j = 1.to(5).oneOf()
    all { i * j == 20, i > j, x' = i } }
  val inv = x != 5 }`, "i = 5\nj = 4"},
		{"local action", `module main { var x: int
  action init = x' = 0
  action step = { action go = x' = 1
    go }
  val inv = x != 1 }`, "go"},
		{"an action as argument", `module main { var x: int
  action both(a, b) = all { a, b }
  action set1 = x' = 1
  action init = x' = 0
  action step = both(set1, true)
  val inv = x != 1 }`, "both(b = true)\n  set1"},
		{"an operator as argument", `module main { var x: int
  def inc(n) = n + 1
  action apply(f, n) = x' = f(n)
  action init = x' = 0
  action step = apply(inc, 6)
  val inv = x != 7 }`, "apply(n = 6)"},
		{"an argument that is an infinite set", `module main { var x: int
  action put1(s, n) = x' = n
  action init = x' = 0
  action step = put1(tuples(Int, Bool), 4)
  val inv = x != 4 }`, "put1(s = tuples(Int, Set(false, true)), n = 4)"},
		{"locals with the same name", `module main { var x: int
  action a(i) = { nondet j = Set(i).oneOf()
    x' = j }
  action init = x' = 0
  action step = { nondet j = Set(8).oneOf()
    a(j) }
  val inv = x != 8 }`, "j = 8\na(i = 8)\n  j = 8"},
		{"another choice in an action that was over", `module main { var x: int
  var y: int
  action pick = { nondet i = 1.to(3).oneOf()
    x' = i }
  action other = { nondet j = 1.to(3).oneOf()
    y' = j }
  action init = all { x' = 0, y' = 0 }
  action step = all { pick, other }
  val inv = x != 3 or y != 2 }`, "pick\n  i = 3\nother\n  j = 2"},
		{"another branch in an action that was over", `module main { var x: int
  var y: int
  action pick = any { x' = 1, x' = 2, x' = 3 }
  action other = { nondet j = 1.to(3).oneOf()
    y' = j }
  action init = all { x' = 0, y' = 0 }
  action step = all { pick, other }
  val inv = x != 3 or y != 2 }`, "pick\nother\n  j = 2"},
		{"a definition as argument", `module main { var x: int
  action send(k) = x' = x + k
  action recv(k) = x' = x - k
  action anyNode(act) = { nondet n = Set(1, 2).oneOf()
    act(n) }
  action init = x' = 0
  action step = any { anyNode(recv), anyNode(send) }
  val inv = x < 2 }`, "anyNode\n  n = 2\n  send(k = 2)"},
		{"a definition as argument of an argument", `module main { var x: int
  action send(k) = x' = x + k
  action inner(f) = f(2)
  action outer(g) = inner(g)
  action init = x' = 0
  action step = outer(send)
  val inv = x < 2 }`, "outer\n  inner\n    send(k = 2)"},
		{"a lambda and a local definition as argument", `module main { var x: int
  action send(k) = x' = x + k
  action apply(act) = act(2)
  action init = x' = 0
  action step = { action mine(m) = send(m + 1)
    any { apply(k => send(k)), apply(mine) } }
  val inv = x != 3 }`, "apply\n  mine(m = 2)\n    send(k = 3)"},
		{"the same branches inside and outside of another any", `module main { var x: int
  var y: int
  action move = any { x' = x + 1, x' = x + 2 }
  action both(a, b) = all { a, b }
  action init = all { x' = 0, y' = 0 }
  action step = any {
    both(move, y' = 1),
    both(y' = 2, any { move, x' = 9 }) }
  val inv = x != 9 }`, "both"},
		{"instance", `module M { const N: int
  var x: int
  action start = x' = 0
  action go(k) = x' = N + k }
module main { import M(N = 5) as m
  action init = m::start
  action step = m::go(1)
  val inv = m::x != 6 }`, "main::m::go(k = 1)"},
	} {
		t.Run(c.name, func(t *testing.T) {
			r, err := runSource(t, c.src)
			if err != nil {
				t.Fatal(err)
			}
			for _, trace := range r.Violated {
				if len(trace.Steps) != len(trace.States) {
					t.Fatalf("%d steps for %d states", len(trace.Steps), len(trace.States))
				}
				if got := events(trace.Steps[len(trace.Steps)-1], false); got != c.want {
					t.Errorf("got\n%s\nwant\n%s", got, c.want)
				}
			}
			if len(r.Violated) != 1 {
				t.Errorf("%d violations", len(r.Violated))
			}
		})
	}
}

// TestPlaces checks where a mistake is, and what is around it.
func TestPlaces(t *testing.T) {
	for _, c := range []struct{ name, src, pos, calls, done string }{
		{"in an operator", `module main { var x: int
  pure def half(n) = 10 / n
  action go(n) = x' = half(n)
  action init = x' = 0
  action step = go(x)
  val inv = true }`, "2:22", "go(n = 0) at 5:17\n  half(n = 0) at 3:23", "go(n = 0) at 5:17"},
		{"after other actions", `module main { var x: int
  var y: int
  action a = x' = 1
  action init = all { x' = 0, y' = 0 }
  action step = all { a, y' = Map(1 -> 2).get(x) }
  val inv = true }`, "5:31", "", "a at 5:23"},
		{"after calls and actions that are over", `module main { var x: int
  var y: int
  var z: int
  pure def twice(n) = 2 * n
  action a(n) = x' = twice(n)
  action b = y' = 1
  action c = z' = twice(3) / x
  action init = all { x' = 0, y' = 0, z' = 0 }
  action step = all { a(2), b, c }
  val inv = true }`, "7:19", "c at 9:32", "a(n = 2) at 9:23\nb at 9:29\nc at 9:32"},
		{"in a definition that fold gets by its name", `module main { var x: int
  pure def apply(acc, op) = acc + 10 / op
  pure def runAll(ops) = ops.foldl(0, apply)
  action init = x' = 0
  action step = x' = runAll([5, 2, x])
  val inv = true }`, "2:35", "runAll(ops = [5, 2, 0]) at 5:22\n  apply(acc = 7, op = 0) at 3:39", ""},
		{"in a definition that forall gets through a parameter", `module main { var x: int
  pure def okFor(k) = inner(k)
  pure def inner(k) = 1 / (2 - k) > 0
  pure def every(s, f) = s.forall(f)
  action init = x' = 0
  action step = x' = x
  val inv = Set(1, 2).every(okFor) }`, "3:23",
			"every(s = Set(1, 2)) at 7:13\n  okFor(k = 2) at 4:35\n    inner(k = 2) at 2:23", ""},
		{"in a local definition that map gets by its name, after calls that are over", `module main { var x: int
  pure def id(k) = k
  action init = x' = 0
  action step = { def half(k) = 4 / k
    x' = Set(1, 2).map(id).size() + [1, x].foldl(0, (a, b) => a + b) + Set(x).map(half).size() }
  val inv = true }`, "4:33", "half(k = 0) at 5:83", ""},
		{"with a choice", `module main { var x: int
  action init = x' = 0
  action step = { nondet i = 0.to(3).oneOf()
    x' = 6 / (2 - i) }
  val inv = true }`, "4:10", "", "i = 2 at 3:19"},
		{"in a property", `module main { var x: int
  action init = begin(0)
  action step = x' = x
  val bad = List(1)[x + 3] == 1
  action begin(n) = x' = n
  val inv = bad }`, "4:13", "bad at 6:13", ""},
		{"a variable is not set", `module main { var x: int
  var y: int
  action init = all { x' = 0, y' = 0 }
  action one = x' = 1
  action step = one
  val inv = true }`, "", "", "one at 5:17"},
		{"a variable is set twice", `module main { var x: int
  action init = x' = 0
  action one = x' = 1
  action step = all { one, x' = 2 }
  val inv = true }`, "4:28", "", "one at 4:23"},
		// The checker for types will refuse these two.
		{"a condition that is no Boolean", `module main { var x: int
  action keep = x' = x
  action init = x' = 0
  action step = all {
    keep,
    x }
  val inv = true }`, "6:5", "", "keep at 5:5"},
		{"the last condition is no Boolean", `module main { var x: int
  action keep = x' = x
  action init = x' = 0
  action step = all { keep, if (true) x + 1 else 2 }
  val inv = true }`, "4:29", "", "keep at 4:23"},
		{"in the initial action", `module main { var x: int
  action init = x' = 1 / 0
  action step = x' = x
  val inv = true }`, "2:22", "", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := runSource(t, c.src)
			var m *eval.Mistake
			if !errors.As(err, &m) {
				t.Fatalf("got %v", err)
			}
			pos := place(m.Pos)
			if pos != "" && !strings.Contains(err.Error(), "main.qnt:"+pos+": [QNT") {
				t.Errorf("the text has no place: %v", err)
			}
			if pos != c.pos {
				t.Errorf("at %s, want %s: %v", pos, c.pos, err)
			}
			if got := events(m.Calls, true); got != c.calls {
				t.Errorf("calls\n%s\nwant\n%s", got, c.calls)
			}
			if got := events(m.Done, true); got != c.done {
				t.Errorf("done\n%s\nwant\n%s", got, c.done)
			}
		})
	}
}

// TestExplainCosts checks that explaining neither costs a result nor takes much longer than
// the search, which skips a branch that would lead to the same states again.
func TestExplainCosts(t *testing.T) {
	spec, names := flat(t, `module main { var clock: int
  var cfg: Set[int]
  action reset = { nondet s = 1.to(18).powerset().oneOf()
    all { cfg' = s, clock' = 0 } }
  action tick = all { clock' = clock + 1, cfg' = Set() }
  action init = all { clock' = 0, cfg' = Set() }
  action step = any { reset, tick }
  val inv = clock < 400
  val a = clock == 397
  val b = clock == 398
  val c = clock == 399 }`, "init", "step", "inv", "a", "b", "c")
	ctx, cancel := context.WithTimeout(t.Context(), 8*time.Second)
	defer cancel()
	r, err := Run(ctx, spec, Options{Init: names[0], Step: names[1], Invariants: names[2:3], Observations: names[3:]})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Violated) != 1 || len(r.Reached) != 3 {
		t.Errorf("%d violated, %d reached", len(r.Violated), len(r.Reached))
	}
	if s := describe(r); strings.Contains(s, unexplained) {
		t.Error("a step has no explanation")
	}
}

// TestExplainFull checks that a search that finds too many states explains what it has found,
// also if two traces begin with the same steps.
func TestExplainFull(t *testing.T) {
	spec, names := flat(t, `module main { var x: int
  action start(n) = x' = n
  action init = start(0)
  action step = { nondet i = Set(1).oneOf()
    x' = x + i }
  val one = x == 1
  val two = x == 2 }`, "init", "step", "one", "two")
	r, err := Run(t.Context(), spec, Options{Init: names[0], Step: names[1], Observations: names[2:], MaxStates: 10})
	if err != nil {
		t.Fatal(err)
	}
	if r.Complete {
		t.Error("the search is complete")
	}
	for i, name := range names[2:] {
		want := "start(n = 0)" + strings.Repeat("\ni = 1", i+1)
		var got []string
		if trace := r.Reached[name]; trace != nil {
			for _, es := range trace.Steps {
				got = append(got, events(es, false))
			}
		}
		if got := strings.Join(got, "\n"); got != want {
			t.Errorf("%s: got\n%s\nwant\n%s", name, got, want)
		}
	}
}

// TestCompilePlaces checks where a mistake is that shows before anything runs. The checker for
// types will find these first.
func TestCompilePlaces(t *testing.T) {
	for _, c := range []struct{ src, want string }{
		{`module main { var x: int
  action init = x' = 0
  action step = { nondet i = 3
    x' = i }
  val i = 1
  val inv = i == 1 }`, "main.qnt:3:19: step: nondet i must be the oneOf of a set"},
		{`module main { var x: int
  pure def f(a, b) = a + b
  val sum = f(1)
  action init = x' = 0
  action step = x' = sum
  val inv = true }`, "main.qnt:3:13: sum: f has 2 parameters, and gets 1"},
	} {
		_, err := runSource(t, c.src)
		if err == nil || !strings.HasSuffix(err.Error(), c.want) {
			t.Errorf("got %v, want %s", err, c.want)
		}
	}
}

// TestExplainStops checks that nothing is explained after the context has ended.
func TestExplainStops(t *testing.T) {
	spec, names := flat(t, `module main { var x: int
  action init = x' = 0
  action step = x' = x + 1
  val seen = x == 2 }`, "init", "step", "seen")
	s := &search{explaining: explaining{spec: spec, names: names}, o: Options{Init: names[0], Step: names[1]}}
	var err error
	if s.model, err = eval.Compile(spec, names...); err != nil {
		t.Fatal(err)
	}
	trace := &Trace{Vars: s.model.Vars, States: [][]value.Value{{value.Int(0)}, {value.Int(1)}}}
	s.traces = []*storedTrace{{Trace: trace, refs: []ref{0, 1}}}
	ctx, cancel := context.WithCancel(t.Context())
	defer s.stopWith(ctx)()
	cancel()
	for start := time.Now(); !s.late.Load() || !s.stop.Load(); time.Sleep(time.Millisecond) {
		if time.Since(start) > 5*time.Second {
			t.Fatal("the end of the context stops nothing")
		}
	}
	// There is no store, so to explain a step would crash.
	s.explainTraces()
	if len(trace.Steps) != 2 || trace.Steps[0] != nil || trace.Steps[1] != nil {
		t.Errorf("got %v", trace.Steps)
	}
}
