package exec

import (
	"cmp"
	"math/rand/v2"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// TestCalls checks which action a step takes, and its data. docs/design.md says where quint run --mbt gives other names.
func TestCalls(t *testing.T) {
	const actions = `
  var n: int
  action init = n' = 0
  action up(by) = n' = n + by
  action twice(by) = up(by * 2)
  action two = any { up(1), n' = n + 5 }
  action picks(a) = { nondet k = Set(1, 2).oneOf() n' = a + k }
  action helper(m) = m > 0
  action unnamed(_, by) = n' = n + by
  action change(v, e) = v' = e
  def holds(f) = all { f(1), n < 9 }
  action chooser(f) = any { f(1), f(2) }
  action tick(a) = all { n >= 0, a }
  action after(a) = all { a, helper(1) }
  action before(a) = all { helper(1), a }
  action outer(a) = before(a)
  action hides = before(up(1))
  action pair(a, b) = all { a, b }
  action some(a) = any { a, n' = 3 }
  def plain(a) = all { n < 9, a }
  def both(a, b) = all { a, b }
  def noted(a, k) = all { a, helper(k) }
  action apply(f, x) = all { n >= 0, f(x) }
  action again(g) = apply(g, 4)
  action pay = up
  action refund = pay
  action check = helper
  action either(k) = any { n' = k, n' = k + 1 }
  action through(x) = either(x + 5)
  action guarded(x) = any { all { helper(x), any { n' = x, n' = 9 } } }
  action chosen(a) = { nondet j = Set(1).oneOf() nondet i = Set(2).oneOf() all { i + j > 0, up(a) } }
`
	for _, c := range []struct{ step, want string }{
		{"up(3)", "up(by = 3)"},
		{"n' = 1", ""},
		{"any { n' = 1, up(2) }", "; up(by = 2)"},
		{"any { up(1), up(2) }", "up(by = 1); up(by = 2)"},
		{"any { twice(1), two }", "twice(by = 1); two; up(by = 1)"},
		{"any { all { helper(1), up(1) }, all { n > 9, up(3) } }", "helper(m = 1)"},
		{"{ nondet b = Set(1, 2).oneOf() any { up(b), n' = b } }", "(b = 1); (b = 2); up(by = 1); up(by = 2)"},
		{"any { picks(5), all { two } }", "picks(a = 5, k = 1); picks(a = 5, k = 2); two; up(by = 1)"},
		{"{ nondet b = Set(1, 2).oneOf() picks(b) }", "picks(a = 1, k = 1); picks(a = 1, k = 2); picks(a = 2, k = 1); picks(a = 2, k = 2)"},
		{"any { unnamed(1, 2), change(n, 7) }", "change(e = 7); unnamed(by = 2)"},
		{"if (n == 0) any { up(1) } else two", "up(by = 1)"},
		{"all { any { helper(1), 2 > 1 }, up(4) }", "helper(m = 1); up(by = 4)"},
		{"all { any { 1 < 2, false }, 2 > 1, up(4) }", "up(by = 4)"},
		{"{ action local(q) = up(q) any { local(3), all { false, up(1) } } }", "local(q = 3)"},
		// Only what is declared as action has a name that counts.
		{"{ def c(k) = all { k > 0, n < 9 } any { all { c(1), up(1) } } }", "up(by = 1)"},
		{"{ pure def c(k) = if (k > 5) k > 6 else all { k > 0 } any { all { c(1), up(1) } } }", "up(by = 1)"},
		{"any { all { holds(k => k > 0), up(2) } }", "up(by = 2)"},
		{"chooser(k => up(k))", "up(by = 1); up(by = 2)"},
		{"chooser(k => n' = k)", "chooser"},
		{"chooser(up)", "up(by = 1); up(by = 2)"},
		// An action that is an argument counts before the one that gets it.
		{"any { tick(up(1)), tick(n' = 3) }", "tick; up(by = 1)"},
		{"any { tick(tick(picks(1))) }", "picks(a = 1, k = 1); picks(a = 1, k = 2)"},
		{"tick(any { up(1), n' = 3 })", "tick; up(by = 1)"},
		{"any { before(up(1)), after(up(2)), outer(up(3)) }", "up(by = 1); up(by = 2); up(by = 3)"},
		{"any { before(n' = 1), after(n' = 2) }", "after; before"},
		{"any { before(after(up(1))), after(before(n' = 2)) }", "before; up(by = 1)"},
		{"any { pair(n > -1, up(1)), pair(up(2), helper(2)) }", "up(by = 1); up(by = 2)"},
		{"any { all { up(1), before(helper(3)) }, all { helper(2), before(up(4)) } }", "helper(m = 2); up(by = 1)"},
		{"any { hides, n' = 4 }", "; hides"},
		// The argument of a later call does not count.
		{"any { all { tick(n > -1), tick(up(1)) } }", "tick(a = true)"},
		{"any { all { pair(n > -1, n < 9), before(up(1)) } }", "pair(a = true, b = true)"},
		{"any { all { tick(n < 9), plain(up(1)) } }", "tick(a = true)"},
		{"any { noted(tick(n' = 1), 3), noted(n' = 2, 4) }", "helper(m = 4); tick"},
		// An operator is an argument, too, and so is a lambda.
		{"any { apply(up, 3), apply(twice, 1), again(up) }", "twice(by = 1); up(by = 3); up(by = 4)"},
		{"any { apply(k => up(k), 3), apply(k => n' = k, 5) }", "apply(x = 5); up(by = 3)"},
		{"any { all { apply(helper, 1), up(2) } }", "apply(x = 1)"},
		{"any { all { apply(helper, 1), tick(up(2)) }, all { apply(helper, 3), plain(up(4)) } }", "apply(x = 1); apply(x = 3)"},
		// Another name for an action is a name of its own.
		{"any { pay(1), refund(2), up(3), apply(pay, 4) }", "pay(by = 1); pay(by = 4); refund(by = 2); up(by = 3)"},
		{"{ action local = pay any { local(1), pay(2) } }", "local(by = 1); pay(by = 2)"},
		{"any { all { check(1), up(1) }, all { helper(2), up(2) } }", "check(m = 1); helper(m = 2)"},
		// An alternative that calls nothing has the name of the action around the any, and not of one before it.
		{"any { all { helper(1), either(2) } }", "either(k = 2)"},
		{"any { all { helper(1), through(2) } }", "through(x = 2)"},
		{"any { all { helper(1), tick(either(2)) } }", "either(k = 2)"},
		{"any { all { helper(1), before(any { n' = 1, up(2) }) } }", "before; up(by = 2)"},
		{"any { all { helper(1), any { n' = 1, n' = 2 } }, guarded(3) }", "; guarded(x = 3)"},
		// The order of the choices is not a part of the call.
		{"chosen(5)", "chosen(a = 5, i = 2, j = 1)"},
		{"any { all { tick(n' = 3), helper(1) } }", "tick"},
		{"any { all { tick(n == 0), up(1) } }", "tick(a = true)"},
		// Here, Quint has the name of the action that gets the argument, and no name for the parts of its any.
		{"any { after(two) }", "two; up(by = 1)"},
		{"any { some(up(1)) }", "some; up(by = 1)"},
	} {
		got, err := callsOf(t, "module main {"+actions+"  action step = "+c.step+"\n}", false, new(atomic.Bool))
		if err != nil {
			t.Fatalf("%s: %v", c.step, err)
		}
		slices.Sort(got)
		if g := strings.Join(slices.Compact(got), "; "); g != c.want {
			t.Errorf("%s: got %s, want %s", c.step, g, c.want)
		}
	}
}

// TestCallsOfArguments checks that an argument counts more than the action that gets it, and not more than any other one around it. The names are those of quint run --mbt.
func TestCallsOfArguments(t *testing.T) {
	const actions = `
  var n: int
  var m: int
  action init = all { n' = 0, m' = 0 }
  action up = n' = 1
  action move(k) = m' = k
  action tick(a) = a
  action does(f) = f(3)
  action first(a) = all { tick(up), a }
  action second(a) = all { a, tick(up) }
  action inside(a) = all { up, tick(a) }
  action deeper(a) = first(tick(a))
  action operator(f) = all { tick(up), does(f) }
  action another(a) = all { a, does(k => n' = k) }
`
	for step, want := range map[string]string{
		"first(m' = 2)": "first", "first(move(2))": "move",
		"second(m' = 2)": "second", "second(move(2))": "move",
		"inside(m' = 2)": "inside", "inside(move(2))": "move",
		"deeper(move(2))": "move",
		"operator(move)":  "move",
		"another(m' = 2)": "another", "another(move(2))": "move",
		"all { tick(up), m' = 2 }": "up", "all { tick(m' = 2), up }": "tick",
	} {
		got, err := callsOf(t, "module main {"+actions+"  action step = any { "+step+" }\n}", false, new(atomic.Bool))
		if err != nil {
			t.Fatalf("%s: %v", step, err)
		}
		if name, _, _ := strings.Cut(strings.Join(got, "; "), "("); name != want {
			t.Errorf("%s: got %s, want %s", step, name, want)
		}
	}
}

// TestCallsAroundAny checks the rule for an alternative that calls no action, on random steps: it has the name of the action around the any, whatever comes before the any. Quint has no name there, so a
// comparison with it says nothing. Each layer around a step knows how it changes the names of the ways through it.
func TestCallsAroundAny(t *testing.T) {
	const actions = `
  var n: int
  action init = n' = 0
  action up(by) = n' = n + by
  action helper(m) = m > 0
  action either(k) = any { n' = k, n' = k + 1 }
  action through(x) = either(x + 5)
  action tick(a) = all { n >= 0, a }
  action deep(a) = tick(a)
  action before(a) = all { helper(2), a }
  action some(a) = any { a, n' = 3 }
  action pair(a, b) = all { a, b }
  action choice(k) = any { k > 0, k < 9 }
  action after(a) = all { a, choice(1) }
  def plain(a) = all { n < 9, a }
`
	// An empty name stands for a way that calls no action.
	cores := []struct {
		step  string
		names []string
	}{
		{"any { n' = 1, n' = 2 }", []string{""}},
		{"any { up(1), n' = 2 }", []string{"up", ""}},
		{"any { all { helper(1), any { n' = 1, n' = 2 } }, up(1) }", []string{"", "up"}},
		{"either(3)", []string{"either"}},
		{"through(3)", []string{"through"}},
	}
	// around is the action that the layer is. more is true if it has another alternative, and last if it has another any after the step, which then counts.
	layers := []struct {
		step, around string
		more, last   bool
	}{
		{"all { helper(1), % }", "", false, false},
		{"all { n == 0, % }", "", false, false},
		{"if (n == 0) % else n' = 9", "", false, false},
		{"{ nondet i = Set(1, 2).oneOf() % }", "", false, false},
		{"any { %, n' = 4 }", "", true, false},
		{"any { all { helper(1), % }, n' = 4 }", "", true, false},
		{"plain(%)", "", false, false},
		{"tick(%)", "tick", false, false},
		{"deep(%)", "deep", false, false},
		{"before(%)", "before", false, false},
		{"some(%)", "some", true, false},
		{"pair(helper(1), %)", "pair", false, false},
		{"after(%)", "after", false, true},
	}
	r := rand.New(rand.NewPCG(1, 2))
	for range 500 {
		core := cores[r.IntN(len(cores))]
		step, want := core.step, slices.Clone(core.names)
		for range r.IntN(6) {
			l := layers[r.IntN(len(layers))]
			step = strings.Replace(l.step, "%", step, 1)
			if l.last {
				want = []string{""}
			}
			if l.more {
				want = append(want, "")
			}
			for i, name := range want {
				want[i] = cmp.Or(name, l.around)
			}
		}
		got, err := callsOf(t, "module main {"+actions+"  action step = "+step+"\n}", false, new(atomic.Bool))
		if err != nil {
			t.Fatalf("%s: %v", step, err)
		}
		for i := range got {
			got[i], _, _ = strings.Cut(got[i], "(")
		}
		slices.Sort(got)
		slices.Sort(want)
		if got, want = slices.Compact(got), slices.Compact(want); !slices.Equal(got, want) {
			t.Errorf("%s: got %q, want %q", step, got, want)
		}
	}
}

func programOf(t *testing.T, text string) *core.Program {
	t.Helper()
	p, main, err := specgen.Load(map[string]string{"main.qnt": text})
	if err != nil {
		t.Fatalf("%v\n%s", err, text)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatalf("%v\n%s", err, text)
	}
	return program
}

// callsOf returns the calls of the steps from the state 0.
func callsOf(t *testing.T, text string, skip bool, stop *atomic.Bool) (got []string, err error) {
	t.Helper()
	program := programOf(t, text)
	m, err := New(program, Options{Explain: true})
	if err != nil {
		t.Fatal(err)
	}
	x := m.Explainer(stop)
	from := State(slices.Repeat([]value.Value{value.Int(0)}, len(program.Vars)))
	var calls []Call
	err = x.Calls(1, from, skip, func(_ State, c Call) {
		got = append(got, Event{Name: c.Action, Args: c.Data}.String())
		calls = append(calls, c)
	})
	if err == nil && !skip {
		checkWays(t, text, program, from, calls)
	}
	return got, err
}

// TestSkipMistakes checks that a mistake only ends the choices that lead to it, and that nothing of them stays.
func TestSkipMistakes(t *testing.T) {
	const actions = `
  var n: int
  action init = n' = 0
  action up(by) = n' = n + by
  action multi = any { up(1), up(2) }
  action both(a, b) = any { up(a), { nondet k = Set(1, 2).oneOf() up(k / b) } }
`
	for step, want := range map[string]string{
		"any { up(1 / n), up(2) }":                                                "up(by = 2)",
		"{ nondet k = Set(0, 2, 3).oneOf() up(6 / k) }":                           "up(by = 3); up(by = 2)",
		"any { all { up(1), 1 / n > 0 }, up(2) }":                                 "up(by = 2)",
		"any { all { multi, 1 / n > 0 }, all { multi, n < 1 } }":                  "up(by = 1); up(by = 2)",
		"any { both(1, 0), both(2, 1) }":                                          "up(by = 1); up(by = 2); up(by = 1); up(by = 2)",
		"any { { nondet k = 1.to(1 / n).oneOf() up(k) }, up(4) }":                 "up(by = 4)",
		"{ nondet k = 0.to(2).oneOf() any { up(6 / k), all { k == 0, up(9) } } }": "up(by = 9); up(by = 6); up(by = 3)",
		"all { n / 0 == 1, any { up(1), up(2) } }":                                "",
	} {
		text := "module main {" + actions + "  action step = " + step + "\n}"
		got, err := callsOf(t, text, true, new(atomic.Bool))
		if g := strings.Join(got, "; "); g != want || (err != nil) != (len(got) == 0) {
			t.Errorf("%s: got %s and %v, want %s", step, g, err, want)
		}
		if _, err := callsOf(t, text, false, new(atomic.Bool)); err == nil {
			t.Errorf("%s has no mistake", step)
		}
	}
	var stop atomic.Bool
	stop.Store(true)
	if got, err := callsOf(t, "module main {"+actions+"  action step = any { up(1), { nondet k = 1.to(9).oneOf() up(k) } }\n}", true, &stop); err != ErrStopped {
		t.Errorf("got %v and %v after a stop", got, err)
	}
}
