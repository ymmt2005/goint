package lower_test

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/lower"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

const modeModule = `module lib {
  const B: bool
  const F: int => bool
  temporal t = B
  temporal up2(n) = F(n)
}
module m {
  type Option = Some(int) | None
  type Holder = Has(bool) | Not
  import lib(B = true, F = n => n > 0) as l
  var x: int
  action init = x' = 0
  action up = x' = x + 1
  pure def positive(n) = n > 0
  temporal t = 1 < 2
  temporal over(n) = n > 0
  temporal name = positive
  temporal block = { pure val k = 1  positive }
  pure def same(b) = b
  pure def ignore(b) = true
  def apply(f, b) = f(b)
  pure def ignoreOperator(f) = true
  def ignoreAgain(f) = ignoreOperator(f)
  temporal can(b) = enabled(all { b, up })
  temporal canIgnore(b) = enabled(all { ignore(b), up })
  temporal canCall(f, b) = enabled(all { f(b), up })
  temporal picked(b) = always({ nondet i = Set(b).oneOf()  all { i, up } }.orKeep(x))
  temporal after(b) = always({ nondet i = Set(1).oneOf()  all { i > 0, b, up } }.orKeep(x))
  temporal fair(b) = strongFair(all { same(ignore(b)), up }, x)
`

// modeSources are in the Temporal mode, though none of them has another effect than to read the state. The first one is not, and could stand in the place of each.
var modeSources = []string{
	"1 < 2",
	"enabled(up)", "always(1 < 2)", "eventually(true)", "t", "over(1)", "name(1)", "block(1)", "l::t", "l::up2(1)",
	"{ temporal k = 1 < 2  k }", "{ temporal k = 1 < 2  ignore(k) }", "{ temporal k = positive  k(1) }", "{ temporal k(n) = n > 0  k(1) }", "apply(name, 1)", "apply(enabled, up)", "canCall(positive, 1)",
}

// modeCarriers are ways to pass on a value, also to where nothing uses it.
var modeCarriers = []string{
	"%s", "same(%s)", "ignore(%s)", "apply(same, %s)", "apply(ignore, %s)", "apply(b => b, %s)", "apply(b => true, %s)", "ignoreOperator(n => %s)", "ignoreAgain(n => %s)", "ignoreOperator({ pure val k = 1  n => %s })", "not(%s)", "(%s iff true)", "all { %s, true }",
	"{ temporal h = %s  h }", "{ def f(b) = b  f(%s) }", "{ def f(b) = true  f(%s) }", "{ def f = ignore  f(%s) }",
	"(%s, 1)._1", "(1, %s)._1 > 0", "{ a: %s }.a", "Set(%s).exists(b => b)", "Set(%s).exists(b => ignore(b))", "Set(1).exists(n => %s)", "Map(1 -> %s).get(1)",
	"(if (%s) true else false)", "(match Has(%s) { | Has(b) => b | Not => false })", "(match (if (%s) Some(1) else None) { | Some(n) => true | None => false })",
	"Set(1).fold(%s, (acc, e) => acc)", "Set(%s).fold(true, (acc, e) => e)", "Set(1).fold(true, (acc, e) => %s)", "[1].foldl(%s, (acc, e) => acc)", "[1].foldr(%s, (e, acc) => acc)",
}

// modePlaces cannot be in the Temporal mode. %d is a number for the name.
var modePlaces = []string{
	"val p%d = %s", "pure val p%d = %s", "def p%d(n) = %s", "pure def p%d(n) = %s", "invariant p%d = %s", "observation p%d = %s", "assume p%d = %s",
	"action p%d = %s", "action p%d = all { %s, up }", "action p%d = any { up, all { %s, up } }", "run p%d = init.then(all { %s, up })", "run p%d = init.expect(%s)",
	"val p%d = { val v = %s  v }", "action p%d = { action v = %s  all { v, up } }",
	"action p%d = { nondet i = Set(%s).oneOf()  all { i, up } }", "temporal p%d = always({ nondet i = Set(%s).oneOf()  all { i, up } }.orKeep(x))",
	"temporal p%d = always({ nondet i = Set(1).oneOf()  all { i > 0, %s, up } }.orKeep(x))",
	"temporal p%d = enabled(all { %s, up })", "temporal p%d = weakFair(all { %s, up }, x)", "temporal p%d = strongFair(all { %s, up }, x)",
	"temporal p%d = can(%s)", "temporal p%d = canIgnore(%s)", "temporal p%d = fair(%s)", "temporal p%d = canCall(ignore, %s)", "temporal p%d = canCall(b => true, %s)",
	"temporal p%d = Set(%s).exists(b => enabled(all { b, up }))", "temporal p%d = Set(%s).exists(b => enabled(all { ignore(b), up }))",
	"temporal p%d = Set(%s).fold(true, (acc, e) => enabled(all { e, up }))",
	"temporal p%d = [%s].foldr(true, (e, acc) => enabled(all { e, up }))",
	"import lib(B = %[2]s, F = n => true) as p%[1]d", "import lib(B = true, F = n => %[2]s) as p%[1]d",
}

// modeForms are definitions with what they are refused for, or nothing.
var modeForms = []struct{ text, refused string }{
	// What the caller gives to an action can be in the Temporal mode, also if there is a nondet in the action.
	{"temporal p%d = always(give(next(x)).orKeep(x))", ""},
	{"temporal p%d = always(giveOne(next(x)).orKeep(x))", ""},
	{"temporal p%d = always(giveOne(next(x) + 1).orKeep(x))", ""},
	{"temporal p%d = always({ temporal nx = next(x)  giveOne(nx) }.orKeep(x))", ""},
	{"temporal p%d = always((guarded(next(x) > x) implies x > 0).orKeep(x))", ""},
	{"temporal p%d = always(guarded(enabled(up)).orKeep(x))", ""},
	{"temporal p%d = always(guarded(t).orKeep(x))", ""},
	{"temporal p%d = always(guardedAgain(next(x) > x).orKeep(x))", ""},
	{"temporal p%d = always(picked(enabled(up)))", ""},
	{"temporal p%d = always(after(enabled(up)))", ""},
	{"action p%d = guarded(enabled(up))", "its qualifier must be temporal"},
	{"action p%d = guardedAgain(t)", "its qualifier must be temporal"},
	{"temporal p%d = enabled(guarded(enabled(up)))", "enabled needs an action"},
	{"temporal p%d = enabled(guardedAgain(t))", "enabled needs an action"},
	{"temporal p%d = weakFair(guarded(t), x)", "weakFair needs an action"},
	{"temporal p%d = always({ nondet i = Set(1).oneOf()  all { i > 0, enabled(up), up } }.orKeep(x))", "after nondet i"},
	{"temporal p%d = always({ nondet i = Set(1).oneOf()  guarded(t) }.orKeep(x))", "after nondet i"},
	{"temporal p%d = always({ nondet i = Set(t).oneOf()  all { i, up } }.orKeep(x))", "nondet i needs"},
	{"action p%d(b) = { nondet i = Set(1).oneOf()  all { b, t, up } }", "after nondet i"},
	// The result for one element is an argument for the next one.
	{"temporal p%d = Set(1, 2).fold(true, (acc, e) => enabled(all { acc, up }))", "enabled needs an action"},
	{"temporal p%d = [1, 2].foldl(true, (acc, e) => enabled(all { acc, up }))", "enabled needs an action"},
	{"temporal p%d = [1, 2].foldr(true, (e, acc) => enabled(all { acc, up }))", "enabled needs an action"},
	{"temporal p%d = Set(1, 2).fold(true, (acc, e) => acc and enabled(all { e > 0, up }))", ""},
	{"temporal p%d = [1, 2].foldr(true, (e, acc) => acc and enabled(all { e > 0, up }))", ""},
	{"temporal p%d = Set(1, 2).fold(true, (acc, e) => and { acc, enabled(up), weakFair(up, x) })", ""},
	{"temporal f%[1]d(g) = Set(1, 2).fold(true, g)  temporal p%[1]d = f%[1]d((acc, e) => enabled(all { acc, up }))", "enabled needs an action"},
	{"temporal g%[1]d(acc, e) = enabled(all { acc, up })  temporal p%[1]d = Set(1, 2).fold(true, g%[1]d)", "enabled needs an action"},
	{"temporal h%[1]d(g, s) = Set(1).fold(s, (a, e) => g(a))  temporal p%[1]d = h%[1]d(a => a and enabled(up), true)", ""},
	{"temporal h%[1]d(g, s) = Set(1).fold(s, (a, e) => g(a))  temporal p%[1]d = h%[1]d(a => enabled(all { a, up }), true)", "enabled needs an action"},
	{"temporal p%d = { temporal f(g) = Set(1, 2).fold(true, g)  f((acc, e) => acc) and f((acc, e) => enabled(all { acc, up })) }", "enabled needs an action"},
	{"temporal p%d = { temporal f(g) = Set(1, 2).fold(true, (acc, e) => g(acc))  f(acc => acc) and f(acc => acc and enabled(up)) }", ""},
	{"temporal p%d = { temporal f(g, s) = Set(1, 2).fold(true, (acc, e) => g(all { acc, s }))  f(acc => true, enabled(up)) }", ""},
	{"temporal p%d = { temporal f(g, s) = Set(1, 2).fold(true, (acc, e) => g(all { acc, s }))  f(acc => enabled(all { acc, up }), enabled(up)) }", "enabled needs an action"},
	// Here, the type of an argument is only a variable.
	{"temporal p%d = always(using(twice, canUp, x >= 0) or x == 3)", "enabled needs an action"},
	{"temporal p%d = always(usingName(twice, canUp, x >= 0) or x == 3)", "enabled needs an action"},
	{"temporal p%d = always(usingBlock(twice, canUp, x >= 0) or x == 3)", "enabled needs an action"},
	{"temporal p%d = always(using((h, s) => twice(h, s), canUp, x >= 0) or x == 3)", "enabled needs an action"},
	{"temporal p%d = always(using(twice, a => a and enabled(up), x >= 0) or x == 3)", ""},
	{"temporal p%d = always(using(twice, a => enabled(up), x >= 0) or x == 3)", ""},
	// Nothing calls these operators, but they are arguments.
	{"temporal q%[1]d(b) = enabled(all { ignoreOperator(n => b), up })  temporal p%[1]d = q%[1]d(enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(b) = { val v = b  enabled(all { ignoreOperator(n => v), up }) }  temporal p%[1]d = q%[1]d(enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(b) = { def k(n) = b  enabled(all { ignoreOperator(k), up }) }  temporal p%[1]d = q%[1]d(enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(f) = enabled(all { ignoreOperator(n => f(n)), up })  temporal p%[1]d = q%[1]d(n => enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(f) = enabled(all { ignoreOperator(f), up })  temporal p%[1]d = q%[1]d(n => enabled(up))", "enabled needs an action"},
	// Here, f is an operator, and the type of the parameter that gets it is only a variable.
	{"temporal q%[1]d(f) = f(1) and enabled(all { ignoring(f), up })  temporal p%[1]d = q%[1]d(n => enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(f) = f(1) and enabled(all { using((h, s) => true, f, x >= 0), up })  temporal p%[1]d = q%[1]d(n => enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(f) = f(1) and enabled(all { ignoring(f), up })  temporal p%[1]d = q%[1]d(n => x > n)", ""},
	{"temporal q%[1]d(g) = enabled(all { ignoring(g), up })  temporal p%[1]d = q%[1]d(n => enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(g) = enabled(all { Set(1).fold(true, (acc, e) => acc and ignoring(g)), up })  temporal p%[1]d = q%[1]d(n => enabled(up))", "enabled needs an action"},
	{"temporal q%[1]d(g) = enabled(all { Set(1).fold(true, (acc, e) => acc and ignoring(g)), up })  temporal r%[1]d(g) = q%[1]d(g)  temporal p%[1]d = r%[1]d(n => enabled(up))", "enabled needs an action"},
	{"action a%[1]d(g) = all { ignoring(g), up }  temporal q%[1]d(g) = enabled(a%[1]d(g))  temporal p%[1]d = q%[1]d(n => enabled(up))", "enabled needs an action"},
	// These are local definitions that nothing uses.
	{"temporal q%[1]d(b) = enabled(all { { def k(n) = b  true }, up })  temporal p%[1]d = q%[1]d(enabled(up))", ""},
	{"temporal q%[1]d(b) = enabled(all { { val k = b  true }, up })  temporal p%[1]d = q%[1]d(enabled(up))", ""},
	// Nothing uses these.
	{"action p%d = { temporal k = always(x > 0)  up }", ""},
	{"action p%d = { temporal k(n) = always(x > n)  up }", ""},
	{"val p%d = { temporal k = enabled(up)  temporal h = k  x > 0 }", ""},
	{"action p%d = { temporal k = enabled(enabled(up))  up }", "enabled needs an action"},
	{"action p%d = { val k = enabled(up)  up }", "its qualifier must be temporal"},
}

// TestTemporalModeForms has what TestTemporalMode cannot combine.
func TestTemporalModeForms(t *testing.T) {
	lines := []string{
		"action give(v) = x' = v", "action giveOne(v) = { nondet i = Set(v).oneOf()  x' = i }",
		"action guarded(b) = { nondet i = Set(1).oneOf()  all { i > 0, b, up } }", "action guardedAgain(b) = { nondet i = Set(1).oneOf()  all { i > 0, guarded(b) } }",
	}
	lines = append(lines, "temporal canUp(p) = enabled(all { p, up })", "def twice(f, s) = Set(1, 2).fold(s, (a, e) => f(a))", "def using(h, f, p) = h(f, p)", "def ignoring(h) = true",
		"temporal usingName(h, f, p) = { val g = f  h(g, p) }", "temporal usingBlock(h, f, p) = { val z = 1  h({ val k = 1  f }, p) }")
	helpers := len(lines)
	for i, f := range modeForms {
		lines = append(lines, fmt.Sprintf(f.text, i))
	}
	got := refused(t, lines)
	for i, line := range lines {
		want := ""
		if i >= helpers {
			want = modeForms[i-helpers].refused
		}
		if (got[i] != "") != (want != "") || !strings.Contains(got[i], want) {
			t.Errorf("%s\nrefused: %q, want: %q", line, got[i], want)
		}
	}
}

// refused returns the lines after modeModule with a mistake. No mistake hides another one, since each line is a definition of its own.
func refused(t *testing.T, lines []string) map[int]string {
	t.Helper()
	p := load(t, modeModule+strings.Join(lines, "\n")+"\n}\n")
	info, err := types.Check(p)
	if err != nil {
		t.Fatal(err)
	}
	out := map[int]string{}
	if err := lower.Check(p, info); err != nil {
		var errs syntax.Errors
		if !errors.As(err, &errs) {
			t.Fatal(err)
		}
		for _, e := range errs {
			line, _ := e.Span.Pos.Line()
			out[line-strings.Count(modeModule, "\n")-1] = e.Error()
		}
	}
	return out
}

// TestTemporalMode checks that nothing in the Temporal mode gets to where this is not possible, on any way, and that this is the only reason to refuse one of these definitions.
func TestTemporalMode(t *testing.T) {
	for _, source := range modeSources {
		plain := source == modeSources[0]
		var lines []string
		wrong := map[int]bool{}
		add := func(place, what string, is bool) {
			wrong[len(lines)] = is
			lines = append(lines, fmt.Sprintf(place, len(lines), what))
		}
		for i, carrier := range modeCarriers {
			what := fmt.Sprintf(carrier, source)
			add("temporal p%d = %s", what, false)
			for _, place := range modePlaces {
				// This carrier has a temporal definition of its own.
				add(place, what, !plain || strings.Contains(carrier, "temporal"))
			}
			// Two ways after another, each one with a third of the others.
			for j := i % 3; j < len(modeCarriers); j += 3 {
				both := carrier + modeCarriers[j]
				for _, place := range []string{"val p%d = %s", "temporal p%d = canIgnore(%s)"} {
					add(place, fmt.Sprintf(modeCarriers[j], what), !plain || strings.Contains(both, "temporal"))
				}
			}
		}
		got := refused(t, lines)
		for i, line := range lines {
			msg := got[i]
			// Nobody can make a temporal definition of a nondet.
			if (msg != "") != wrong[i] || msg != "" && !strings.Contains(msg, "temporal definition") || strings.Contains(msg, "nondet i uses") {
				t.Errorf("%s\nrefused: %q, want %v", line, msg, wrong[i])
			}
		}
	}
}

// TestTemporalModeOfOperators is TestTemporalMode for operators without a call.
func TestTemporalModeOfOperators(t *testing.T) {
	var lines []string
	operators := []string{"positive", "n => n > 0", "{ pure val k = 1  n => n > k }", "over", "name", "block", "l::up2", "{ temporal k(n) = n > 0  k }", "{ temporal k = positive  k }", "n => over(n)", "n => enabled(up)"}
	for i, o := range operators {
		lines = append(lines, fmt.Sprintf("import lib(B = true, F = %s) as i%d", o, i), fmt.Sprintf("def d%d = %s", i, o), fmt.Sprintf("temporal t%d = %s", i, o))
	}
	got := refused(t, lines)
	for i, line := range lines {
		if want := i/3 > 2 && i%3 < 2; (got[i] != "") != want {
			t.Errorf("%s\nrefused: %q, want %v", line, got[i], want)
		}
	}
}

// TestTemporalModeOfConditions is TestTemporalMode for what somebody can write on the command line.
func TestTemporalModeOfConditions(t *testing.T) {
	p := load(t, modeModule+"}\n")
	m, err := p.Main("m")
	if err != nil {
		t.Fatal(err)
	}
	for i, source := range modeSources {
		for _, carrier := range modeCarriers {
			what := fmt.Sprintf(carrier, source)
			for _, c := range [][3]string{{"all { " + what + ", init }", "up", "true"}, {"init", "all { " + what + ", up }", "true"}, {"init", "up", what}} {
				_, err := compile.Module(p, m, c[:2], c[2:])
				if want := i > 0 || strings.Contains(carrier, "temporal"); (err != nil) != want {
					t.Errorf("%q: got %v, want a mistake: %v", c, err, want)
				}
			}
		}
	}
}

// TestLongChainOfMode has definitions that call another one twice, and something in the Temporal mode that they pass on. Nothing needs to write out these calls.
func TestLongChainOfMode(t *testing.T) {
	defer lower.SetMaxSize(10_000)()
	for _, tt := range []struct{ first, next, property string }{
		{"def d0(c) = c", "def d%d(c) = d%d(c) and d%[2]d(c)", "always(d60(enabled(up)))"},
		{"temporal d0(n) = enabled(x' = n)", "temporal d%d(n) = d%d(n) and d%[2]d(n)", "always(d60(x))"},
		{"temporal d0(a) = enabled(a)", "temporal d%d(a) = d%d(id(a))", "always(d60(up))"},
		{"temporal d0(a) = enabled(a)", "temporal d%d(a) = d%d(id(a))", "always(d60(up).orKeep(x))"},
		// A fold in the function of another one, and one after another.
		{"temporal d0(n) = enabled(x' = n)", "temporal d%d(n) = Set(1).fold(true, (acc, e) => acc and d%d(n))", "always(d60(x))"},
		{"temporal d0(n) = enabled(x' = n)", "temporal d%d(n) = Set(1).fold(d%d(n), (acc, e) => acc and n > 0)", "always(d60(x))"},
		{"def d0(c) = c", "def d%d(c) = [1].foldl(c, (acc, e) => acc and d%d(acc))", "always(d60(enabled(up)))"},
		{"action d0(v) = { nondet i = Set(1, 2).oneOf()  all { i > 0, x' = v } }", "action d%d(v) = any { d%d(v), d%[2]d(v) }", "always(enabled(d60(1)))\ntemporal other(v) = always(d60(next(x) + v).orKeep(x))"},
	} {
		text := modeModule + "action id(a) = a\n" + tt.first + "\n"
		for i := range 60 {
			text += fmt.Sprintf(tt.next, i+1, i) + "\n"
		}
		p := load(t, text+"temporal property = "+tt.property+"\n}\n")
		m, err := p.Main("m")
		if err != nil {
			t.Fatal(err)
		}
		if _, err := compile.Temporal(p, m, []string{"init", "up"}, nil, []string{"property"}); err != nil {
			t.Errorf("%s: %v", tt.next, err)
		}
	}
}

// TestNestedFolds has a fold in the function of a fold, and so on. goint must not go through the inner ones twice for each outer one.
func TestNestedFolds(t *testing.T) {
	defer lower.SetMaxSize(10_000)()
	for _, tt := range []struct{ start, end string }{
		{"Set(1).fold(true, (a%d, e%[1]d) => a%[1]d and ", ")"}, {"[1].foldl(true, (a%d, e%[1]d) => a%[1]d and ", ")"}, {"[1].foldr(true, (e%[1]d, a%[1]d) => a%[1]d and ", ")"},
		{"Set(1).fold(", ", (acc, e) => acc and x > 0)"},
	} {
		text := "enabled(up)"
		for i := range 30 {
			start := tt.start
			if strings.Contains(start, "%") {
				start = fmt.Sprintf(start, i)
			}
			text = start + text + tt.end
		}
		p := load(t, modeModule+"temporal property = always("+text+")\n}\n")
		m, err := p.Main("m")
		if err != nil {
			t.Fatal(err)
		}
		if _, err := compile.Temporal(p, m, []string{"init", "up"}, nil, []string{"property"}); err != nil {
			t.Errorf("%s: %v", tt.start, err)
		}
	}
}

// TestUnusedTemporalDefinition has temporal formulas in places that need a value or an action. Nothing uses them, so nothing must translate them.
func TestUnusedTemporalDefinition(t *testing.T) {
	const module = modeModule + `
  action local = { temporal k = always(x < 3)  up }
  action first = { temporal k = next(x)  temporal h = k  up }
  action given(n) = { temporal k(i) = always(x < i + n)  up }
  action calls = given(1)
  pure def operator = { temporal k = eventually(1 < 2)  n => n > 0 }
  val value = { temporal k = always(x < 3)  x < 9 }
  temporal property = always(enabled(local) or value or operator(x) or enabled(calls) or { temporal k = always(x < 3)  x == 3 }) and { temporal k = always(x < 9)  temporal h(n) = k or x == n  h(1) }
}
`
	p := load(t, module)
	m, err := p.Main("m")
	if err != nil {
		t.Fatal(err)
	}
	for _, step := range []string{"up", "local", "first", "given(2)", "calls", "{ temporal k = always(x < 3)  up }", "all { operator(x), up }"} {
		if _, err := compile.Temporal(p, m, []string{"init", step}, []string{"value", "operator(x)", "{ temporal k = always(x < 3)  x < 9 }"}, []string{"property"}); err != nil {
			t.Errorf("%s: %v", step, err)
		}
	}
}
