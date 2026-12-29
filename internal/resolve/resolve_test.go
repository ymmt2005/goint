package resolve

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/syntax"
)

// write makes files of a text in which a line such as "== dir/a.qnt" starts each file. The
// first one is main.qnt if it has no such line. It returns the path of the first file.
func write(t *testing.T, text string) string {
	t.Helper()
	dir := t.TempDir()
	if !strings.HasPrefix(text, "== ") {
		text = "== main.qnt\n" + text
	}
	first := ""
	for _, part := range strings.Split("\n"+text, "\n== ")[1:] {
		name, body, _ := strings.Cut(part, "\n")
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
		if first == "" {
			first = path
		}
	}
	return first
}

// The modules that most cases use.
const library = `
module P { var x: int
  action putP(v) = x' = v
  val cur = x }
module M { const N: int
  var x: int
  action putM(v) = x' = v + N
  val cur = x
  pure val n = N
  pure def twice(i) = 2 * i
  action zero = x' = 0 }
`

// Two modules with an instance of M that has the same name.
const counter = `
module Counter { const Max: int
  var c: int
  action setC(v) = c' = v
  val cur = c }`

const twoExports = `
module A { import M(N = 1) as m
  export m
  val seenA = m::x }
module B { import M(N = 2) as m
  import A.seenA
  export m
  val seenB = m::x }`

// TestMistakes checks the place, the code and the text of what is wrong.
func TestMistakes(t *testing.T) {
	for _, c := range []struct{ src, want string }{
		{`module m { val a = b }`, `main.qnt:1:20: [QNT404] Name 'b' not found`},
		{`module m { val a = b(1) }`, `main.qnt:1:20: [QNT404] Name 'b' not found`},
		{`module m { val a = { val b = 1 b } + b }`, `main.qnt:1:38: [QNT404] Name 'b' not found`},
		{`module m { val a = Set(1).map(x => x) == Set(x) }`, `main.qnt:1:46: [QNT404] Name 'x' not found`},
		{`module m { type T = int val a = T }`, `main.qnt:1:33: [QNT404] Name 'T' not found`},
		{`module m { var x: T }`, `main.qnt:1:19: [QNT404] Type alias 'T' not found`},
		{`module m { val T = 1 def f(a: Set[T]): int = 1 }`, `main.qnt:1:35: [QNT404] Type alias 'T' not found`},
		{`module m { val a = { val b: T = 1 b } }`, `main.qnt:1:29: [QNT404] Type alias 'T' not found`},
		{`module m { type T = int def f(T: T): int = 1 }`, `main.qnt:1:34: [QNT404] Type alias 'T' not found`},
		{`module m { type T = int val a = { val T: T = 1 { val b: T = 1 b } } }`, `main.qnt:1:57: [QNT404] Type alias 'T' not found`},
		{"module m { val a = 1\n var a: int }", "main.qnt:1:12: [QNT101] Conflicting definitions found for name 'a' in module 'm'\nmain.qnt:2:2: [QNT101] Conflicting definitions found for name 'a' in module 'm'"},
		{"module a { val x = 1 }\nmodule m { import a.*\n val x = 1 }", "main.qnt:2:12: [QNT101] Conflicting definitions found for name 'x' in module 'm'\nmain.qnt:3:2: [QNT101] Conflicting"},
		{`module m { val size = 1 }`, `main.qnt:1:12: [QNT101] Built-in name 'size' is redefined in module 'm'`},
		{`module m { def f(size) = 1 }`, `main.qnt:1:18: [QNT101] Built-in name 'size' is redefined in module 'm'`},
		{`module m { def f(a, a) = 1 }`, `main.qnt:1:21: [QNT101] Conflicting definitions found for name 'a' in module 'm'`},
		{`module m { val a = { val b = 1 Set(2).map(b => b) } }`, "main.qnt:1:43: [QNT101] Conflicting definitions found for name 'b' in module 'm'"},
		{"module m { val a = b\n val b = a\n val c = a }", "main.qnt:1:12: [QNT099] Found cyclic"},
		{`module m { def f(a) = f(a) }`, `main.qnt:1:12: [QNT099] Found cyclic`},
		{`module m { val a = { val b = b b } }`, `main.qnt:1:22: [QNT099] Found cyclic`},
		{`module m { type T = Set[T] }`, `main.qnt:1:12: [QNT099] Found cyclic`},
		{library + `module m { import M(N = k) as a val k = a::n }`, `main.qnt:12:12: [QNT099] Found cyclic`},
		{`module m { import b.* }`, `main.qnt:1:12: [QNT405] Module 'b' not found`},
		{`module m { export b.* }`, `main.qnt:1:12: [QNT405] Module 'b' not found`},
		{`module m { import m.* }`, `main.qnt:1:12: [QNT407] Cannot import 'm' inside 'm'`},
		{"module a { import b.* }\nmodule b { import a.* }", `main.qnt:2:12: [QNT098] Cyclic imports among: a, b`},
		{"module a { }\nmodule a { }", `main.qnt:2:1: [QNT101] Multiple modules conflict on the same name: a`},
		{`module m { import b.* from "./b" }`, `main.qnt:1:12: [QNT013] import ... from './b': could not load `},
		{"== main.qnt\nmodule m { import b.* from \"./b\" }\n== b.qnt\nmodule b { val a = }", `b.qnt:1:20: [QNT000] expected an expression`},
		{"== main.qnt\nmodule m { import b.* from \"./b\"\n import c.* from \"./B\" }\n== b.qnt\nmodule b { }", `main.qnt:2:2: [QNT408] Importing two files that only differ in case: `},
		{library + `module m { import P.b }`, `main.qnt:12:12: [QNT404] Name 'P::b' not found`},
		{library + `module m { import P(N = 1).* }`, `main.qnt:12:21: [QNT406] Instantiation error: 'N' not found in 'P'`},
		{library + `module m { import M(n = 1).* }`, `main.qnt:12:21: [QNT406] Instantiation error: 'n' is not a constant in 'M'`},
		{library + `module m { import M(N = 1, N = 2).* }`, `main.qnt:12:28: [QNT406] Instantiation error: 'N' gets two values`},
		// The value would be ignored.
		{library + "module A { import M(N = 10).* }\nmodule m { import A(N = 100).* }", `main.qnt:13:21: [QNT406] Instantiation error: 'N' already has a value in 'A'`},
		{library + "module A { import M(N = 10) as i\n export i }\nmodule m { import A(i::N = 100).* }", `main.qnt:14:21: [QNT406] Instantiation error: 'i::N' already has a value in 'A'`},
		{library + "module A { import M as a\n import M(N = 1) as b }\nmodule B { import A(b::N = 2).* }", `main.qnt:14:21: [QNT406]`},
		// In this order, goint once took the first one.
		{`module M { const N: int }
module A { const K: int
  import M.*
  export M.* }
module C { import A(K = 1).*
  import A(K = 2).*
  export A.* }
module main { import C(N = 3) as c }`, "main.qnt:8:24: [QNT406] Instantiation error: 'N' of 'C' can come from "},
		{counter[1:] + `
module A { import Counter as raw
  import Counter(Max = 3) as Counter
  export Counter as e }
module main { import A.*
  val v = e::cur }`, "main.qnt:9:11: [QNT101] 'e::cur' can come from "},
		{`module Timer { const Limit: int
  val expired = Limit > 5 }
module Common { import Timer(Limit = 3) as short
  import Timer(Limit = 9) as long
  export short.*
  export long.* }
module main { import Common.*
  val v = expired }`, "main.qnt:8:11: [QNT101] 'expired' can come from main.qnt:3:17 or from main.qnt:4:3, "},
		{library + twoExports[1:] + "\nmodule m { import A.*\n import B.*\n val v = m::x }", `main.qnt:21:10: [QNT101] 'm::x' can come from `},
		{library + twoExports[1:] + "\nmodule m { import B.*\n import A.*\n val v = m::x }", `main.qnt:21:10: [QNT101] 'm::x' can come from `},
		// An import does not go further by itself.
		{library + "module a { import P.* }\nmodule m { import a.*\n val b = cur }", `main.qnt:14:10: [QNT404] Name 'cur' not found`},
		{library + "module a { import M(N = 1) as i }\nmodule m { import a.*\n val b = i::cur }", `main.qnt:14:10: [QNT404] Name 'i::cur' not found`},
		// Quint takes the last import here, and says nothing.
		{library + "module m { import M(N = 1).*\n import M(N = 2).*\n val b = n }", `main.qnt:14:10: [QNT101] 'n' can come from `},
		{library + "module m { import M.*\n import M(N = 2).*\n val b = cur }", `main.qnt:14:10: [QNT101] 'cur' can come from `},
	} {
		path := write(t, c.src)
		_, err := Load(path)
		if _, ok := err.(syntax.Errors); !ok {
			t.Errorf("%s\n got %v\nwant %s", c.src, err, c.want)
			continue
		}
		if got := strings.ReplaceAll(err.Error(), filepath.Dir(path)+string(filepath.Separator), ""); !strings.HasPrefix(got, c.want) {
			t.Errorf("%s\n got %s\nwant %s", c.src, got, c.want)
		}
	}
	if _, err := Load(filepath.Join(t.TempDir(), "none.qnt")); !os.IsNotExist(err) {
		t.Errorf("got %v for a file that is not there", err)
	}
}

// TestActions checks what can be the initial action or a step.
func TestActions(t *testing.T) {
	p, err := Load(write(t, `
module lib { var x: int
  const C: bool
  action go = x' = 1
  val still = x == 1 }
module main { import lib(C = true) as l
  var n: int
  const k: bool
  action init = n' = 0
  action moved(i) = n' = i
  val v = n > 1
  def d = n > 1
  pure val pv = 1 > 2
  pure def pd = 1 > 2
  temporal t = always(n > 0)
  run r = init.then(init)
  invariant i = n > 0
  observation o = n > 0 }`))
	if err != nil {
		t.Fatal(err)
	}
	m, err := p.Main("main")
	if err != nil {
		t.Fatal(err)
	}
	for text, kind := range map[string]string{
		"init": "", "l::go": "", "(init)": "", "moved(2)": "", "all { init, v }": "",
		// Quint takes these expressions too.
		"false": "", "n > 1": "", "not(v)": "",
		"v": "val", "(v)": "val", "d": "def", "pv": "pure val", "pd": "pure def", "t": "temporal", "r": "run", "i": "invariant", "o": "observation",
		"n": "var", "k": "const", "l::still": "val", "l::x": "var", "l::C": "const",
	} {
		want := ""
		if kind != "" {
			name := strings.Trim(text, "()")
			want = fmt.Sprintf("[QNT501] %s %s is no action, so it cannot be the initial action or the step", kind, name)
		}
		for i, actions := range [][]string{{text, "init"}, {"init", text}} {
			_, err := p.With(m, actions, nil, nil)
			got := ""
			if err != nil {
				got = err.Error()
			}
			if !strings.HasSuffix(got, want) || (got == "") != (want == "") {
				t.Errorf("%s as the action %d: got %q, want %q", text, i, got, want)
			}
		}
		q, err := p.With(m, nil, []string{text}, nil)
		if err != nil {
			t.Errorf("%s as a property: %v", text, err)
		} else if q.Conditions[0].Action {
			t.Errorf("%s is no action", text)
		}
	}
}

// TestKnowsAllBuiltins makes sure that no built-in name of Quint is forgotten.
func TestKnowsAllBuiltins(t *testing.T) {
	b, err := os.ReadFile("../conformance/testdata/builtins.json")
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	if err := json.Unmarshal(b, &names); err != nil {
		t.Fatal(err)
	}
	for _, name := range names {
		if !builtin[name] {
			t.Errorf("%s is missing", name)
		}
	}
}

// TestLoadTwoPaths loads a file that is reached by two relative paths, from several directories.
func TestLoadTwoPaths(t *testing.T) {
	dir := filepath.Dir(filepath.Dir(write(t, `== specs/main.qnt
module main { import B.* from "./b"
  import C.* from "../lib/c"
  import T from "./main_types"
  val ok = b == c }
module Shared { pure val s = 1 }
== specs/main_types.qnt
module T { import Shared.* from "../specs/main"
  pure val t = s }
== specs/b.qnt
module B { pure val b = 1 }
== lib/c.qnt
module C { import B.* from "../specs/b"
  pure val c = b }
`)))
	for _, c := range []struct{ from, path string }{
		{".", "specs/main.qnt"},
		{"specs", "main.qnt"},
		{"specs", "../specs/main.qnt"},
		{"lib", "../specs/main.qnt"},
		{"lib", filepath.Join(dir, "specs/main.qnt")},
	} {
		t.Run(c.from+" "+filepath.Base(filepath.Dir(c.path)), func(t *testing.T) {
			t.Chdir(filepath.Join(dir, c.from))
			p, err := Load(c.path)
			if err != nil {
				t.Fatal(err)
			}
			if m, err := p.Main(""); err != nil || m.Name != "main" {
				t.Errorf("the main module is %v: %v", m, err)
			}
		})
	}
}

// TestSameNameAfterOthers checks that names in an expression mean the same after other expressions, which have names of their own. For the names
// themselves, package conformance has what Quint says.
func TestSameNameAfterOthers(t *testing.T) {
	outer := []string{
		"def f(k) = %s val t = f(1)", "val t = Set(1).map(k => %s)", "val t = { val k = 1 %s }", "val t = { def k(i) = i %s }", "val t = { def g(k) = %s g(1) }",
		"val t = { val k = %s k }", "action t = { nondet k = Set(1).oneOf() x' = %s }", "val k = 1 val t = %s",
	}
	inner := []string{
		"Set(1).map(k => k).size()", "Set(1).fold(0, (i, k) => k)", "{ val k = 2 k }", "{ def k(i) = 2 k(1) }", "{ def h(k) = k h(1) }", "{ val j = 2 { val k = j k } }",
	}
	before := []string{"Set(1).map(a => a).size()", "{ val a = 1 a }", "{ def a(b) = b a(1) }", "Set(1).map(a => { val b = a Set(b).map(c => c) }).size()", "Set((1, 2)).map(((a, b)) => a).size()"}
	verdict := func(text string) string {
		_, err := LoadWith("m.qnt", func(string) ([]byte, error) { return []byte("module m { var x: int " + text + " }"), nil })
		var errs syntax.Errors
		if errors.As(err, &errs) {
			return errs[0].Code
		}
		return fmt.Sprint(err)
	}
	refused := 0
	for _, o := range outer {
		for _, i := range inner {
			want := verdict(fmt.Sprintf(o, i))
			if want != "<nil>" {
				refused++
			}
			for _, b := range before {
				text := fmt.Sprintf(o, "("+b+" + "+b+" + "+i+")")
				if got := verdict(text); got != want {
					t.Errorf("%s, want %s as without the expressions before it: %s", got, want, text)
				}
			}
		}
	}
	if refused == 0 || refused == len(outer)*len(inner) {
		t.Errorf("%d are refused, so this test compares nothing", refused)
	}
}
