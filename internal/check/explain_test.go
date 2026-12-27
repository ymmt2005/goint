package check

import (
	"context"
	"errors"
	"fmt"
	"runtime"
	"strings"
	"testing"
	"testing/synctest"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// program compiles the module main of a text.
func program(t *testing.T, src string, properties ...string) (*core.Program, error) {
	t.Helper()
	p, err := resolve.LoadWith("main.qnt", func(string) ([]byte, error) { return []byte(src), nil })
	if err != nil {
		t.Fatal(err)
	}
	return conformance.Program(p, "main", properties...)
}

// actions is program with other actions than init and step.
func actions(t *testing.T, src, init, step string, properties ...string) *core.Program {
	t.Helper()
	p, main, err := specgen.Load(map[string]string{"main.qnt": src})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{init, step}, properties)
	if err != nil {
		t.Fatal(err)
	}
	return program
}

// runSource checks a spec with the actions init and step, and the invariant inv.
func runSource(t *testing.T, src string) (*Result, error) {
	t.Helper()
	p, err := program(t, src, "inv")
	if err != nil {
		t.Fatal(err)
	}
	return Run(t.Context(), p, Options{Invariants: []int{2}})
}

func place(p syntax.Pos) string {
	if p.File == nil {
		return ""
	}
	line, column := p.Line()
	return fmt.Sprintf("%d:%d", line, column)
}

func events(es []exec.Event, places bool) string {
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
  action anyNode(act: int => bool): bool = { nondet n = Set(1, 2).oneOf()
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
		{"a variable as an argument of a call that is written out", `module main { var x: int
  var y: int
  action store(f, n) = x' = f(n) + n
  action init = all { x' = 0, y' = 1 }
  action step = all { store(k => k + 3, y), y' = y }
  val inv = x != 5 }`, "store(n = 1)"},
		{"parameters without a name", `module main { var x: int
  action store(_, n) = x' = n
  action both(f, _) = f(1, 2)
  action init = x' = 1
  action step = both((_, k) => store(7, k), 8)
  val inv = x != 2 }`, "both(8)\n  f(1, k = 2)\n    store(7, n = 2)"},
		{"actions that are over inside others", `module main { var x: int
  var y: int
  action a(n) = b(n)
  action b(n) = x' = n
  action c = d
  action d = { nondet k = Set(3).oneOf() y' = k }
  action both = all { a(1), c }
  action init = all { x' = 0, y' = 0 }
  action step = both
  val inv = x != 1 }`, "both\n  a(n = 1)\n    b(n = 1)\n  c\n    d\n      k = 3"},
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
		{"inside a call, after another one in it", `module main { var x: int
  var y: int
  action a(n) = x' = n
  action b(n) = all { a(n), y' = n / x }
  action init = all { x' = 0, y' = 0 }
  action step = b(4)
  val inv = true }`, "4:34", "b(n = 4) at 6:17", "b(n = 4) at 6:17\n  a(n = 4) at 4:23"},
		{"after calls inside others that are over", `module main { var x: int
  var y: int
  action a(n) = all { b(n), true }
  action b(n) = all { x' = n, true }
  action c(n) = y' = n / x
  action init = all { x' = 0, y' = 0 }
  action step = all { a(1), c(4) }
  val inv = true }`, "5:22", "c(n = 4) at 7:29", "a(n = 1) at 7:23\n  b(n = 1) at 3:23\nc(n = 4) at 7:29"},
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
		{"in the initial action", `module main { var x: int
  action init = x' = 1 / 0
  action step = x' = x
  val inv = true }`, "2:22", "", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := runSource(t, c.src)
			var m *exec.Mistake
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

// TestExplainCosts checks that explaining takes only the branch that the search took for a step, and each step once, although several traces have it.
// It counts, since the time depends on the computer and on what else runs there.
func TestExplainCosts(t *testing.T) {
	p, err := program(t, `module main { var clock: int
  var cfg: Set[int]
  action reset = { nondet s = 1.to(8).powerset().oneOf()
    all { cfg' = s, clock' = 0 } }
  action tick = all { clock' = clock + 1, cfg' = Set() }
  action init = all { clock' = 0, cfg' = Set() }
  action step = any { reset, tick }
  val inv = clock < 400
  val a = clock == 397
  val b = clock == 398
  val c = clock == 399 }`, "inv", "a", "b", "c")
	if err != nil {
		t.Fatal(err)
	}
	s, r, err := runSearch(t.Context(), p, Options{Invariants: []int{2}, Observations: []int{3, 4, 5}}, false)
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Violated) != 1 || len(r.Reached) != 3 {
		t.Errorf("%d violated, %d reached", len(r.Violated), len(r.Reached))
	}
	if s := describe(r); strings.Contains(s, unexplained) {
		t.Error("a step has no explanation")
	}
	// The longest trace goes from 0 to 400, and the others are the start of it.
	if n := s.explainer().Tried; n != 401 {
		t.Errorf("it took %d ways to explain 401 steps", n)
	}
}

// TestExplainFull checks that a search that finds too many states explains what it has found,
// also if two traces begin with the same steps.
func TestExplainFull(t *testing.T) {
	p, err := program(t, `module main { var x: int
  action start(n) = x' = n
  action init = start(0)
  action step = { nondet i = Set(1).oneOf()
    x' = x + i }
  val one = x == 1
  val two = x == 2 }`, "one", "two")
	if err != nil {
		t.Fatal(err)
	}
	r, err := Run(t.Context(), p, Options{Observations: []int{2, 3}, MaxStates: 10})
	if err != nil {
		t.Fatal(err)
	}
	if r.Complete {
		t.Error("the search is complete")
	}
	for i, c := range []int{2, 3} {
		want := "start(n = 0)" + strings.Repeat("\ni = 1", i+1)
		var got []string
		if trace := r.Reached[c]; trace != nil {
			for _, es := range trace.Steps {
				got = append(got, events(es, false))
			}
		}
		if got := strings.Join(got, "\n"); got != want {
			t.Errorf("%d: got\n%s\nwant\n%s", c, got, want)
		}
	}
}

// TestExplainStops checks that nothing is explained after the context has ended.
func TestExplainStops(t *testing.T) {
	p, err := program(t, `module main { var x: int
  action init = x' = 0
  action step = x' = x + 1
  val seen = x == 2 }`, "seen")
	if err != nil {
		t.Fatal(err)
	}
	s := &search{explaining: explaining{program: p}}
	if s.model, err = exec.New(p, exec.Options{}); err != nil {
		t.Fatal(err)
	}
	trace := &Trace{Vars: s.model.Vars, States: [][]value.Value{{value.Int(0)}, {value.Int(1)}}}
	s.traces = []*storedTrace{{Trace: trace, refs: []ref{0, 1}}}
	synctest.Test(t, func(t *testing.T) {
		ctx, cancel := context.WithCancel(t.Context())
		defer s.stopWith(ctx)()
		cancel()
		synctest.Wait()
		if !s.late.Load() || !s.stop.Load() {
			t.Fatal("the end of the context stops nothing")
		}
	})
	// There is no store, so to explain a step would crash.
	s.explainTraces()
	if len(trace.Steps) != 2 || trace.Steps[0] != nil || trace.Steps[1] != nil {
		t.Errorf("got %v", trace.Steps)
	}
}

// TestPlacesOfLargeSets checks the place of a mistake that shows only when something needs the elements of a set. That is after the expression has given its value.
func TestPlacesOfLargeSets(t *testing.T) {
	for set, of := range map[string]string{"Int": "int", "Nat": "int", "1.to(100000000)": "int", "Set(1).setOfMaps(Int)": "int -> int", "tuples(1.to(3), Nat)": "(int, int)"} {
		for def, want := range map[string]string{
			"action step = s' = " + set:                                                                    "4:15",
			"action step = { nondet k = Set(1, 2).oneOf() s' = " + set + " }":                              "4:46",
			"action step = any { s' = s, { nondet k = " + set + ".oneOf() s' = Set(k) } }":                 "4:31",
			"action step = { val from = " + set + " { nondet k = from.oneOf() s' = Set(k) } }":             "",
			"action pick(from) = { nondet k = from.oneOf() s' = Set(k) }\naction step = pick(" + set + ")": "4:23",
		} {
			if strings.HasPrefix(set, "1.to") && strings.Contains(def, "oneOf() s' = Set(k)") {
				// This is a long search, and no mistake.
				continue
			}
			text := "module main {\nvar s: Set[" + of + "]\naction init = s' = Set()\n" + def + "\nval inv = true }"
			_, err := runSource(t, text)
			var m *exec.Mistake
			if !errors.As(err, &m) || m.Pos.File == nil || want != "" && place(m.Pos) != want {
				t.Errorf("%s: got %v, want the place %s", def, err, want)
			}
		}
	}
}

// TestPlacesOfLargeParts puts such a set into everything that can hold one. The place is that of the set or of what holds it, and not that of the nondet before it, which is over.
func TestPlacesOfLargeParts(t *testing.T) {
	const large = "0.to(2^40)"
	for holder, of := range map[string]string{
		"{ a: " + large + " }": "{ a: Set[int] }", "{ ...{ a: Set(1) }, a: " + large + " }": "{ a: Set[int] }", "{ a: Set(1) }.with(\"a\", " + large + ")": "{ a: Set[int] }",
		"(1, " + large + ")": "(int, Set[int])", "[" + large + "]": "List[Set[int]]", "[].append(" + large + ")": "List[Set[int]]", "Set(" + large + ")": "Set[Set[int]]",
		"Map(1 -> " + large + ")": "int -> Set[int]", "Set(1).mapBy(i => " + large + ")": "int -> Set[int]", "Map(1 -> Set(1)).set(1, " + large + ")": "int -> Set[int]",
		"One(" + large + ")": "Held", "Set(1).map(i => " + large + ")": "Set[Set[int]]", "{ b: { a: " + large + " } }": "{ b: { a: Set[int] } }",
	} {
		for name, step := range map[string]string{
			"directly": "all {\nchoose,\nh' = " + holder + " }", "as an argument": "all {\nchoose,\nsend(" + holder + ") }", "in a value": "all {\nchoose,\nall { " + holder + " == h, h' = h } }",
			"in a nondet": "all {\nchoose,\n{ nondet x = Set(" + holder + ").oneOf() h' = x } }", "in the nondet": "{ nondet k = Set(1, 2).oneOf()\nall { n' = k,\nh' = " + holder + " } }",
			"in a local": "all {\nchoose,\n{ val x = " + holder + " h' = x } }",
		} {
			text := "module main {\ntype Held = One(Set[int]) | None\nvar n: int\nvar h: " + of + "\naction choose = { nondet k = Set(1, 2).oneOf() n' = k }\naction send(x) = h' = x\naction init = all { n' = 0, h' = start }\npure val start = " +
				strings.ReplaceAll(holder, large, "Set(1)") + "\naction step = " + step + "\nval inv = true }"
			_, err := runSource(t, text)
			var m *exec.Mistake
			at := ""
			if errors.As(err, &m) {
				at = place(m.Pos)
				for _, c := range m.Calls {
					if c.Name == "One" {
						// The place is in the definition of the constructor, and the call says from where.
						at = place(c.Pos)
					}
				}
			}
			if !strings.HasPrefix(at, "11:") {
				t.Errorf("%s, %s: got %v, want a place in line 11", holder, name, err)
			}
		}
	}
}

// TestExplainAllocates checks that explaining a long trace does not repeat what the search did only once: a branch that it
// skipped, and a constant. It counts allocations, since they show all work, and hardly depend on the computer.
func TestExplainAllocates(t *testing.T) {
	for name, step := range map[string]string{
		"branch":   "any { all { sets.contains(Set(1)), nondet s = sets.oneOf() val t = s.union(Set(99)) all { t.size() == 2, cfg' = t, clock' = 0 } }, all { clock' = clock + 1, cfg' = cfg } }",
		"constant": "{ nondet s = 1.to(10).powerset().filter(s => s.size() == 2 and s.contains(1)).oneOf() all { s == Set(1, 2), clock' = clock + 1, cfg' = s } }",
	} {
		p, err := program(t, "module main { var clock: int var cfg: Set[int] pure val sets = 1.to(10).powerset() action init = all { clock' = 0, cfg' = Set(1, 2) } action step = "+step+" val inv = clock < 300 }", "inv")
		if err != nil {
			t.Fatal(err)
		}
		s, r, err := runSearch(t.Context(), p, Options{Workers: 1, Invariants: []int{2}}, false)
		if err != nil || len(r.Violated) != 1 || len(s.traces[0].States) != 301 {
			t.Fatalf("%s: %+v, error %v", name, r, err)
		}
		s.x, s.traces[0].Steps = nil, nil
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		s.explainTraces()
		runtime.ReadMemStats(&after)
		if steps := s.traces[0].Steps; len(steps) != 301 || steps[300] == nil {
			t.Errorf("%s: %d steps have an explanation", name, len(steps))
		}
		if n := (after.Mallocs - before.Mallocs) / 300; n > 200 {
			t.Errorf("%s: %d allocations for each step", name, n)
		}
	}
}

// TestInitialBranches checks the actions of initial states if the initial action has more branches than the step.
func TestInitialBranches(t *testing.T) {
	const n = 9
	var spec, any []string
	for i := range n {
		spec = append(spec, fmt.Sprintf("action a%d = all { x' = %d, y' = 7 } val seen%d = x == %d", i, i, i, i))
		any = append(any, fmt.Sprintf("a%d", i))
	}
	var seen []string
	o := Options{}
	for i := range n {
		seen, o.Observations = append(seen, fmt.Sprintf("seen%d", i)), append(o.Observations, 2+i)
	}
	p, err := program(t, "module main { var x: int var y: int "+strings.Join(spec, " ")+" action init = any { "+strings.Join(any, ", ")+" } action step = all { x' = x + 10, y' = y, x < 20 } }", seen...)
	if err != nil {
		t.Fatal(err)
	}
	r, err := Run(t.Context(), p, o)
	if err != nil {
		t.Fatal(err)
	}
	if r.States != 3*n {
		t.Errorf("%d states, want %d", r.States, 3*n)
	}
	for i, c := range o.Observations {
		if r.Reached[c] == nil {
			t.Errorf("seen%d was not reached", i)
		} else if got := events(r.Reached[c].Steps[0], false); !strings.Contains(got, any[i]) {
			t.Errorf("the state %d comes from %q, want %s", i, got, any[i])
		}
	}
}
