package lower_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/lower"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/types"
)

func load(t *testing.T, text string) *resolve.Program {
	t.Helper()
	path := filepath.Join(t.TempDir(), "a.qnt")
	if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
	p, err := resolve.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	return p
}

// check returns the mistakes without the directory of the file.
func check(t *testing.T, p *resolve.Program) string {
	t.Helper()
	info, err := types.Check(p)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Conditions) == 0 {
		err = lower.Check(p, info)
	} else {
		_, err = lower.Program(p, info)
	}
	if err == nil {
		return ""
	}
	return strings.ReplaceAll(err.Error(), filepath.Dir(p.Modules[0].Pos.File.Path)+string(filepath.Separator), "")
}

// TestMessages checks what a mistake says. That it is found is a matter of the conformance suite.
func TestMessages(t *testing.T) {
	for _, tt := range []struct{ name, defs, want string }{
		{"branches", "action s = any { x' = 1, y' = 1 }",
			"a.qnt:4:12: [QNT000] all actions in any must update the same variables, but one updates x, and another one y"},
		{"nothing", "action s = any { all { x' = 1, y' = 1 }, true }",
			"a.qnt:4:12: [QNT000] all actions in any must update the same variables, but one updates x, y, and another one no variable"},
		{"in a call", "action f(a) = any { a, x' = 1 }\naction s = f(y' = 1)",
			"a.qnt:5:12: [QNT000] all actions in any must update the same variables, but one updates y, and another one x, at a.qnt:4:15"},
		{"twice", "action f(a) = all { a, x' = 1 }\naction s = f(x' = 1)",
			"a.qnt:5:12: [QNT202] Multiple updates of variable x in all, at a.qnt:4:15"},
		{"argument", "val s = q::debug(\"a\", x' = 1)",
			"a.qnt:4:23: [QNT000] this updates x, which is not possible in an argument of q::debug"},
		{"temporal argument", "temporal s = Map(1 -> 1).setBy(1, i => next(x))",
			"a.qnt:4:35: [QNT000] this is temporal and depends on x, which is not possible in an argument of setBy"},
		{"pure", "pure def f(a) = a + x",
			"a.qnt:4:1: [QNT200] pure def f reads x, so its qualifier must be def"},
		{"parameters of a val that reads", "val f(a) = a + x",
			"a.qnt:4:1: [QNT200] val f has a parameter, so its qualifier must be def"},
		{"parameters of a val that updates", "val f(a) = x' = a",
			"a.qnt:4:1: [QNT200] val f updates x, so its qualifier must be action"},
		{"parameters of a val", "val f(a, b) = a + b",
			"a.qnt:4:1: [QNT200] val f has 2 parameters, so its qualifier must be def"},
		{"assigned parameter", "def f(a) = a' = 1",
			"a.qnt:4:1: [QNT200] def f updates what its parameters are, so its qualifier must be action"},
		{"invariant", "invariant i = x' = 1",
			"a.qnt:4:1: [QNT200] invariant i can only read the state, but it updates x"},
		{"and", "action s = x' = 1 and y' = 1",
			"a.qnt:4:12: [QNT200] and makes a temporal formula of an action, which only a temporal definition can do, and not action s. Use all { ... } to combine actions"},
		{"an operator in and", "action f(a) = not(a)\naction s = f(x' = 1)",
			"a.qnt:5:12: [QNT200] f makes a temporal formula of an action, which only a temporal definition can do, and not action s"},
		{"the first of two", "action s = (x' = 1) and not(y' = 1)",
			"a.qnt:4:25: [QNT200] not makes a temporal formula of an action, which only a temporal definition can do, and not action s"},
		{"a lambda", "action s = Set(1).exists(i => x' = i)",
			"a.qnt:4:12: [QNT200] exists makes a temporal formula of an action, which only a temporal definition can do, and not action s. Use nondet x = S.oneOf() to pick a value in an action"},
		{"orKeep", "action s = orKeep(x' = 1, x)",
			"a.qnt:4:1: [QNT200] action s is temporal and depends on x, so its qualifier must be temporal"},
		{"a temporal part", "action s = all { x' = 1, always(y > 0) }",
			"a.qnt:4:1: [QNT200] action s is temporal and depends on y, so its qualifier must be temporal"},
		{"temporal", "val v = always(x > 0)",
			"a.qnt:4:1: [QNT200] val v is temporal and depends on x, so its qualifier must be temporal"},
		{"nondet", "action s = { nondet i = 1\nx' = i }",
			"a.qnt:4:25: [QNT204] nondet i must be the oneOf of a set"},
		{"a value that chooses", "val s = { nondet i = Set(1).oneOf()\ni > 0 }",
			"a.qnt:4:1: [QNT200] val s chooses a value with nondet, so its qualifier must be action"},
		{"a property that chooses", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\ninvariant s = coin(1)",
			"a.qnt:6:1: [QNT200] invariant s can only read the state, but it chooses a value with nondet"},
		{"a local definition that chooses in this call", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\ndef f(g) = { val c = g(1)\nc }\naction s = f(coin)",
			""},
		{"a condition that chooses", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\naction s = all { not(coin(1)), x' = 1 }",
			"a.qnt:6:22: [QNT200] not needs a value here, but this chooses one with nondet, which only an action can do"},
		{"an if that chooses", "action s = if ({ nondet i = Set(1, 2).oneOf()\ni > 1 }) x' = 1 else x' = 2",
			"a.qnt:4:18: [QNT200] if needs a value here, but this chooses one with nondet, which only an action can do. Put the nondet before the if"},
		{"a match that chooses", "type T = A | B\naction coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\ndef which(t) = match t { | A => 1 | B => 2 }\naction s = x' = which(if (coin(1)) A else B)",
			"a.qnt:8:27: [QNT200] if needs a value here, but this chooses one with nondet, which only an action can do. Put the nondet before the if"},
		{"a parameter that is a condition", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\ndef neg(a) = not(a)\naction s = all { neg(coin(1)), x' = 1 }",
			"a.qnt:7:18: [QNT200] not needs a value here, but this chooses one with nondet, which only an action can do, at a.qnt:6:18"},
		{"a temporal formula that chooses", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\ntemporal t = not(coin(1))\naction s = all { t, x' = 1 }",
			"a.qnt:7:1: [QNT200] action s is temporal and depends on a nondet, so its qualifier must be temporal"},
		{"enabled in an action", "action s = if (enabled(x' = 1)) x' = 1 else x' = 2",
			"a.qnt:4:1: [QNT200] action s uses enabled, another temporal operator or a temporal definition, so its qualifier must be temporal"},
		{"a constant that chooses", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\n}\nmodule lib { const N: bool }\nmodule n {\nimport m.*\nimport lib(N = not(coin(1))) as l",
			"a.qnt:10:20: [QNT200] not needs a value here, but this chooses one with nondet, which only an action can do"},
		{"an unused argument that chooses", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\ndef ignore(a) = true\naction s = ignore(not(coin(1)))",
			"a.qnt:7:23: [QNT200] not needs a value here, but this chooses one with nondet, which only an action can do"},
		{"orKeep of a choice", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\naction s = coin(1).orKeep(1)",
			"a.qnt:6:1: [QNT200] action s is temporal and depends on a nondet, so its qualifier must be temporal"},
		{"a condition of a run that chooses", "action coin(k) = { nondet i = Set(1, 2).oneOf()\ni > k }\nrun s = (x' = 1).expect(coin(1))",
			"a.qnt:6:25: [QNT200] expect needs a value here, but this chooses one with nondet, which only an action can do"},
		{"only the first in a definition", "action s = all { any { x' = 1, y' = 1 }, any { x' = 1, y' = 1 } }\naction t = any { s, x' = 1 }",
			"a.qnt:4:18: [QNT000] all actions in any must update the same variables, but one updates x, and another one y"},
		{"one in each definition", "action s = any { x' = 1, y' = 1 }\naction t = any { x' = 1, true }",
			"a.qnt:4:12: [QNT000] all actions in any must update the same variables, but one updates x, and another one y\n" +
				"a.qnt:5:12: [QNT000] all actions in any must update the same variables, but one updates x, and another one no variable"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			if got := check(t, load(t, "module m {\nvar x: int\nvar y: int\n"+tt.defs+"\n}\n")); got != tt.want {
				t.Errorf("got  %s\nwant %s", got, tt.want)
			}
		})
	}
}

// TestNoFollowUps checks that a mistake in one definition gives no errors in others, which are correct.
func TestNoFollowUps(t *testing.T) {
	const helpers = `action guarded(c, a) = if (c) a else all { x' = x, y' = y }
action either(f) = any { f(1), all { x' = x, y' = y } }
action both(a, b) = all { a, b }
def pass(a) = a
action first(k, a) = all { k(v => guarded(true, a)), true }
action wrap(k: ((bool) => bool) => bool, g: (bool) => bool): bool = k(v => guarded(v, g(true)))
`
	for _, wrong := range []string{
		"def bad(q) = all { x' = q, y' = 0 }",
		"action bad(q) = all { any { x' = q, y' = 1 }, y' = 0 }",
		"action bad(q) = all { x' = q, x' = 1, y' = 0 }",
	} {
		for _, use := range []string{
			"action s = guarded(x < 3, bad(1))",
			"action s = guarded(x < 3, pass(bad(1)))",
			"action s = any { guarded(x < 3, bad(1)), all { x' = 1, y' = 1 } }",
			"action s = either(bad)",
			"action s = either(q => bad(q))",
			"action s = either(q => pass(bad(q)))",
			"action s = both(bad(1), true)",
			"action s = any { both(bad(1), true), all { x' = 1, y' = 1 } }",
			"action s = { action k = bad(1)\nguarded(x < 3, k) }",
			"action s = match A(1) { | A(i) => bad(i) | B => all { x' = 1, y' = 1 } }",
			"action s = { nondet i = Set(1).oneOf()\nguarded(x < 3, bad(i)) }",
			"action s = first(o => o(true), bad(1))",
			"action s = wrap(o => o(true), v => bad(1))",
			"action s = wrap(o => all { x' = 1, y' = 1 }, v => bad(1))",
			"action s = both(either(bad), true)",
			"action other(a) = guarded(true, both(a, bad(1)))\naction s = other(true)",
		} {
			text := "module m {\ntype T = A(int) | B\nvar x: int\nvar y: int\n" + helpers + wrong + "\n" + use + "\n}\n"
			if got := check(t, load(t, text)); strings.Count(got, "[QNT") != 1 || !strings.HasPrefix(got, "a.qnt:11:") {
				t.Errorf("%s\n%s\ngot %s", wrong, use, got)
			}
		}
	}
}

// TestDeepNesting checks that the work for nested calls does not multiply with each level.
func TestDeepNesting(t *testing.T) {
	nested := func(n int, open, in string) string {
		return strings.Repeat(open, n) + in + strings.Repeat(")", n)
	}
	for _, def := range []string{
		"action s(k: ((bool) => bool) => bool): bool = " + nested(40, "wrap(k, p => ", "p"),
		"action s(k: ((bool) => bool) => bool): bool = " + nested(40, "k(p => ", "p"),
		"action s(f: (bool) => bool, a: bool): bool = " + nested(40, "f(", "a"),
		"action keep(k: ((bool) => bool) => bool, a: bool): bool = k(v => all { v, a })\n" +
			"action s(k: ((bool) => bool) => bool, f: (bool) => bool, a: bool): bool = keep(k, " + nested(40, "f(", "a") + ")",
		"action s(k: ((bool) => bool) => bool, f: (bool) => bool, a: bool): bool = " + nested(40, "wrap(k, p => f(", "p"+strings.Repeat(")", 40)),
	} {
		start := time.Now()
		if got := check(t, load(t, "module m {\naction wrap(k: ((bool) => bool) => bool, g: (bool) => bool): bool = k(v => g(v))\n"+def+"\n}\n")); got != "" {
			t.Error(got)
		}
		if d := time.Since(start); d > 5*time.Second {
			t.Errorf("%v for %s", d, def)
		}
	}
}

// TestInstances checks that the variables of two copies of a module are different, however a spec gets to them.
func TestInstances(t *testing.T) {
	const modules = `module base { const N: int
  var x: int
  action go = x' = N }
module middle { const M: int
  import base(N = M) as b
  action go = b::go
  action both(a) = all { b::go, a }
  action other = b::x' = 1 }
module high { const H: int
  import middle(M = H) as c
  action go = c::go
  action other = c::other }
module m {
  import high(H = 1) as h
  import middle(M = 1) as p
  import middle(M = 2) as q
  action s = %s
}
`
	for def, want := range map[string]string{
		"all { p::go, q::go }":    "",
		"all { p::go, q::other }": "",
		"any { h::go, h::other }": "",
		"all { h::go, h::other }": "a.qnt:17:14: [QNT202] Multiple updates of variable h::c::b::x in all",
		"p::both(q::both(true))":  "",
		"any { p::go, p::other }": "",
		"any { p::go, q::go }":    "a.qnt:17:14: [QNT000] all actions in any must update the same variables, but one updates p::b::x, and another one q::b::x",
		"all { p::go, p::other }": "a.qnt:17:14: [QNT202] Multiple updates of variable p::b::x in all",
		"p::both(q::both(p::go))": "a.qnt:17:14: [QNT202] Multiple updates of variable p::b::x in all, at a.qnt:7:20",
	} {
		if got := check(t, load(t, fmt.Sprintf(modules, def))); got != want {
			t.Errorf("%s:\ngot  %s\nwant %s", def, got, want)
		}
	}
}

func TestConditions(t *testing.T) {
	const text = "module m {\nvar x: int\naction init = x' = 0\naction step = x' = x + 1\naction wrong = any { x' = 1, true }\nval inv = x > 0\naction coin = { nondet i = Set(1, 2).oneOf() i > 1 }\ntemporal tails = not(coin)\naction pick(c, a, b) = if (c) a else b\n}\n"
	for _, tt := range []struct {
		step, property, want string
	}{
		{"step", "inv", ""},
		{"any { step, init }", "inv and x > 0", ""},
		{"step", "step", "[QNT200] a property can only read the state, but this updates x"},
		{"any { step, x > 0 }", "inv", "[QNT000] all actions in any must update the same variables, but one updates x, and another one no variable"},
		{"x' = Set(1).oneOf()", "inv", "[QNT203] oneOf can only be used in the definition of a nondet"},
		{"all { coin, step }", "inv", ""},
		{"all { not(coin), step }", "inv", "[QNT200] not needs a value here, but this chooses one with nondet, which only an action can do"},
		{"if (coin) step else init", "inv", "[QNT200] if needs a value here, but this chooses one with nondet, which only an action can do. Put the nondet before the if"},
		{"all { tails, step }", "inv", "[QNT200] not needs a value here, but this is an action"},
		{"pick(coin, step, init)", "inv", "[QNT200] if needs a value here, but this chooses one with nondet, which only an action can do. Put the nondet before the if, at a.qnt:9:28"},
		{"step", "coin", "[QNT200] this value depends on a nondet, which only an action can do"},
		{"step", "x > 5 or not(coin)", "[QNT200] not needs a value here, but this chooses one with nondet, which only an action can do"},
		{"wrong", "inv", "[QNT000] all actions in any must update the same variables, but one updates x, and another one no variable"},
	} {
		p := load(t, text)
		m, err := p.Main("m")
		if err != nil {
			t.Fatal(err)
		}
		if p, err = p.With(m, []string{"init", tt.step}, []string{tt.property}, nil); err != nil {
			t.Fatal(err)
		}
		// wrong is a mistake in all of them.
		lines := strings.Split(check(t, p), "\n")
		if n := len(lines); n > 2 || (n == 2) != (tt.want != "" && tt.step != "wrong") || !strings.HasSuffix(lines[n-1], tt.want) {
			t.Errorf("step %s and property %s: got %q, want %q", tt.step, tt.property, lines, tt.want)
		}
	}
}

// TestLongChain has definitions that call another one several times, and pass on an operator. All calls of these are written out, so their number has a limit.
func TestLongChain(t *testing.T) {
	defer lower.SetMaxSize(100_000)()
	for levels, want := range map[int]string{6: "", 25: "too large for goint"} {
		var text strings.Builder
		text.WriteString("module m {\naction d0(f, a, b) = any { all { f(a), b }, f(b), a }\n")
		for i := range levels {
			fmt.Fprintf(&text, "action d%d(f, a, b) = any { d%d(f, a, b), d%[2]d(f, b, a), d%[2]d(p => f(p), a, f(b)) }\n", i+1, i)
		}
		text.WriteString("}\n")
		if got := check(t, load(t, text.String())); (got == "") != (want == "") || !strings.Contains(got, want) {
			t.Errorf("%d levels: got %q, want %q", levels, got, want)
		}
	}
}

// TestShared checks that calls share a definition that only gets values. If each call had its own, the program would be too large, since each definition calls another one twice.
func TestShared(t *testing.T) {
	defer lower.SetMaxSize(1000)()
	var text strings.Builder
	text.WriteString("module m {\nvar x: int\naction init = x' = 0\nval v0 = x\ndef f0(a) = a + x\naction a0(a) = x' = a\n")
	for i := range 60 {
		fmt.Fprintf(&text, "val v%d = v%d + v%[2]d\ndef f%[1]d(a) = f%[2]d(a) + f%[2]d(a + 1)\naction a%[1]d(a) = any { a%[2]d(a), a%[2]d(a + 1) }\n", i+1, i)
	}
	text.WriteString("action step = all { v60 > f60(1), a60(1) }\n}\n")
	p := load(t, text.String())
	done := make(chan string, 1)
	go func() {
		m, err := p.Main("m")
		if err != nil {
			t.Error(err)
		}
		_, err = compile.Module(p, m, []string{"init", "step"}, nil)
		done <- fmt.Sprint(err)
	}()
	select {
	case got := <-done:
		if got != "<nil>" {
			t.Error(got)
		}
	case <-time.After(20 * time.Second):
		t.Error("this takes too long")
	}
}

// TestSizeOfProperty checks that a property can be as large as a condition in the step.
func TestSizeOfProperty(t *testing.T) {
	defer lower.SetMaxSize(1000)()
	for terms, want := range map[int]string{300: "", 600: "too large for goint"} {
		large := strings.Repeat("x + ", terms) + "x >= 0"
		p := load(t, "module m {\nvar x: int\naction init = x' = 0\naction step = x' = x + 1\n}\n")
		m, err := p.Main("m")
		if err != nil {
			t.Fatal(err)
		}
		for _, in := range [][2]string{{"step", large}, {"all { " + large + ", step }", "x >= 0"}} {
			_, err := compile.Module(p, m, []string{"init", in[0]}, []string{in[1]})
			if (err == nil) != (want == "") || err != nil && !strings.Contains(err.Error(), want) {
				t.Errorf("%d terms, in the step: %v: got %v, want %q", terms, in[0] != "step", err, want)
			}
		}
	}
}

// TestTreeOfCalls checks that the effects of a value that is there twice do not grow with each level: a walk through a tree of 12 levels.
func TestTreeOfCalls(t *testing.T) {
	var text strings.Builder
	text.WriteString("module m {\nvar x: int\ndef t0(f, node, acc) = acc\n")
	for i := range 12 {
		fmt.Fprintf(&text, "def t%d(f, node, acc) = { val l = t%d(f, 2 * node, acc)\nval r = t%[2]d(f, 2 * node + 1, l)\nf(r, node) }\n", i+1, i)
	}
	text.WriteString("val s = t12((a, k) => a + k, 1, x)\n}\n")
	p := load(t, text.String())
	done := make(chan string, 1)
	go func() { done <- check(t, p) }()
	select {
	case got := <-done:
		if got != "" {
			t.Error(got)
		}
	case <-time.After(20 * time.Second):
		// It needs 0.1 seconds.
		t.Error("this takes too long")
	}
}
