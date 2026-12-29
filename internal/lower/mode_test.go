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
	"{ temporal k = 1 < 2  k }", "{ temporal k = positive  k(1) }", "{ temporal k(n) = n > 0  k(1) }", "apply(name, 1)", "apply(enabled, up)", "canCall(positive, 1)",
}

// modeCarriers are ways to pass on a value, also to where nothing uses it.
var modeCarriers = []string{
	"%s", "same(%s)", "ignore(%s)", "apply(same, %s)", "apply(ignore, %s)", "apply(b => b, %s)", "apply(b => true, %s)", "not(%s)", "(%s iff true)", "all { %s, true }",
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
	"temporal p%d = can(%s)", "temporal p%d = canIgnore(%s)", "temporal p%d = fair(%s)", "temporal p%d = picked(%s)", "temporal p%d = after(%s)", "temporal p%d = canCall(ignore, %s)", "temporal p%d = canCall(b => true, %s)",
	"temporal p%d = Set(%s).exists(b => enabled(all { b, up }))", "temporal p%d = Set(%s).exists(b => enabled(all { ignore(b), up }))",
	"temporal p%d = Set(1).fold(%s, (acc, e) => enabled(all { acc, up }))", "temporal p%d = Set(%s).fold(true, (acc, e) => enabled(all { e, up }))",
	"temporal p%d = [1].foldl(%s, (acc, e) => enabled(all { acc, up }))", "temporal p%d = [%s].foldr(true, (e, acc) => enabled(all { e, up }))",
	"import lib(B = %[2]s, F = n => true) as p%[1]d", "import lib(B = true, F = n => %[2]s) as p%[1]d",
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
