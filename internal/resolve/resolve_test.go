package resolve

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/ir"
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

// TestCopies checks which variables and constants are the same. Each case has an action init,
// and the value ok must be true in the state after it.
func TestCopies(t *testing.T) {
	for _, c := range []struct{ name, vars, src string }{
		// A plain import is always the same module.
		{"same module by two ways", "x", `
module B { import P.*
  val seen = x }
module main { import P.*
  import B.*
  action init = putP(1)
  val ok = cur == 1 and seen == 1 }`},
		// quint compile makes the two variables t::x and x of this. quint run does not.
		{"same module with a prefix", "t::x", `
module B { import P.*
  val seen = x }
module main { import P as t
  import B.*
  action init = t::putP(1)
  val ok = t::cur == 1 and seen == 1 }`},
		{"same module with two prefixes", "t::x", `
module main { import P as t
  import P as u
  action init = t::putP(1)
  val ok = u::cur == 1 and u::x == 1 }`},
		// Quint says "Multiple updates of variable x" for this.
		{"two modules with the same name inside", "P::x x", `
module Q { var x: int
  action putQ(v) = x' = v }
module B { import P.*
  action b(v) = putP(v)
  val seenB = x }
module C { import Q.*
  action c(v) = putQ(v)
  val seenC = x }
module main { import B.*
  import C.*
  action init = all { c(5), b(1) }
  val ok = seenB == 1 and seenC == 5 }`},
		{"single names", "x", `
module main { import P.putP
  import P.cur
  action init = putP(1)
  val ok = cur == 1 }`},
		{"prefix from the module", "P::x", `
module main { import P
  action init = P::putP(1)
  val ok = P::cur == 1 }`},

		// Each instance is a copy.
		{"two instances", "main::a::x main::b::x", `
module main { import M(N = 10) as a
  import M(N = 20) as b
  action init = all { a::putM(1), b::putM(2) }
  val ok = a::x == 11 and b::x == 22 and a::N == 10 and b::n == 20 }`},
		{"instance without a prefix", "main::M::x", `
module main { import M(N = 10).*
  action init = putM(1)
  val ok = x == 11 and N == 10 }`},
		// quint run makes only one variable A::m::x of this, with the constant of a.
		{"instance in an instance", "main::a::A::m::x main::b::A::m::x", `
module A { const K: int
  import M(N = K) as m
  action putA(v) = m::putM(v)
  val seen = m::x }
module main { import A(K = 10) as a
  import A(K = 20) as b
  action init = all { a::putA(1), b::putA(2) }
  val ok = a::seen == 11 and b::seen == 22 }`},
		{"plain import in an instance", "main::a::x main::b::x x", `
module A { const K: int
  import P.*
  action putA(v) = putP(v + K)
  val seen = x }
module main { import A(K = 10) as a
  import A(K = 20) as b
  import P.*
  action init = all { a::putA(1), b::putA(2), putP(3) }
  val ok = a::seen == 11 and b::seen == 22 and x == 3 }`},
		// quint compile takes main::A::x for x in ok.
		{"plain import beside an instance that hides it", "main::A::x x", `
module A { const K: int
  import P.*
  action putA = putP(K)
  val seen = x }
module main { import P.*
  import A(K = 5).*
  action init = all { putP(1), putA }
  val ok = x == 1 and cur == 1 and seen == 5 }`},
		{"instance that two modules share", "A::m::x", `
module A { import M(N = 10) as m
  action putA(v) = m::putM(v)
  val seen = m::x }
module B { import A.*
  action putB = putA(1) }
module C { import A.*
  val seenC = seen }
module main { import B.*
  import C.*
  action init = putB
  val ok = seenC == 11 }`},
		{"the same instance in two modules", "A::m::x B::m::x", `
module A { import M(N = 10) as m
  action putA = m::putM(1)
  val a = m::x }
module B { import M(N = 10) as m
  action putB = m::putM(2)
  val b = m::x }
module main { import A.*
  import B.*
  action init = all { putA, putB }
  val ok = a == 11 and b == 12 }`},

		// Quint forgets the constants of an instance that is exported.
		{"exported instance with a prefix", "q::A::m::x", `
module A { import M(N = 10) as m
  export m
  val seen = m::x }
module C { import A as ac
  val seenC = ac::m::x }
module main { import A as q
  import C.*
  action init = q::m::putM(1)
  val ok = q::seen == 11 and seenC == 11 and q::m::N == 10 }`},
		{"exported instance", "q::A::M::x", `
module A { import M(N = 10).*
  export M.*
  val seen = x }
module main { import A as q
  action init = q::putM(1)
  val ok = q::seen == 11 and q::x == 11 }`},
		{"export", "x", `
module A { import P.*
  export P.* }
module B { import A.*
  export A.cur }
module main { import A.*
  import B.cur
  action init = putP(1)
  val ok = cur == 1 }`},
		{"export with another prefix", "a::r::x", `
module A { import P as p
  export P as r }
module main { import A as a
  action init = a::r::putP(1)
  val ok = a::r::cur == 1 }`},

		// Two modules export an instance under the same name. Each module sees only what the
		// last one before it exports.
		{"export of a module that is there as it is and as an instance", "A::i::c raw::c", counter + `
module A { import Counter as raw
  import Counter(Max = 3) as i
  export Counter.*
  action start = all { raw::setC(1), i::setC(2) } }
module main { import A.*
  action init = start
  val ok = cur == 1 }`},
		{"the same without a prefix for the module", "A::i::c c", counter + `
module A { import Counter.*
  import Counter(Max = 3) as i
  export Counter
  action start = all { setC(1), i::setC(2) } }
module main { import A.*
  action init = start
  val ok = Counter::cur == 1 }`},
		{"the same with the instance first and without a prefix", "a::A::Counter::c a::raw::c", counter + `
module A { import Counter(Max = 3).*
  import Counter as raw
  export Counter as e
  action start = all { raw::setC(1), setC(2) } }
module main { import A as a
  action init = a::start
  val ok = a::e::cur == 1 }`},
		{"export of the prefix of the instance", "A::i::c raw::c", counter + `
module A { import Counter as raw
  import Counter(Max = 3) as i
  export i.*
  action start = all { raw::setC(1), i::setC(2) } }
module main { import A.*
  action init = start
  val ok = cur == 2 }`},
		{"an exported module whose constant main sets", "", counter + `
module A { import Counter as raw
  import Counter(Max = 3) as i
  export Counter.* }
module main { import A(Max = 8) as a
  import Counter(Max = 1) as other
  action init = true
  val ok = a::Max == 8 }`},
		{"patterns at the top of several files", "x", `== main.qnt
module main { import A.* from "./a"
  import C.* from "./c"
  import C as c from "./c"
  pure val (small, big) = (10, 20)
  var x: int
  action init = x' = lo
  val ok = x == 1 and hi == 5 and p == 3 and q == 4 and lo2 == 6 and c::hi2 == 7 and big == 20 }
== a.qnt
module A { pure val (lo, hi) = (1, 5)
  pure val { p, q } = { p: 3, q: 4 } }
== b.qnt
module B { pure val (lo2, hi2) = (6, 7) }
== c.qnt
module C { import B.* from "./b"
  export B.* }`},
		{"a longer name that is also taken", "R::x R::x#2 x", `
module R { var x: int
  action putR(v) = x' = v }
module B { import R.*
  action putB = putR(3)
  val seenB = x }
module main { import B.*
  var x: int
  var R::x: int
  action init = all { x' = 1, R::x' = 2, putB }
  val ok = x == 1 and R::x == 2 and seenB == 3 }`},
		{"exported instances with one name", "B::m::x", twoExports + `
module main { import B.*
  action init = m::putM(0)
  val ok = m::x == 2 and seenB == 2 }`},
		{"exported instances through another module", "B::m::x", twoExports + `
module C { import A.*
  import B.*
  export B.* }
module main { import C.*
  action init = m::putM(0)
  val ok = m::x == 2 }`},
		{"exported instances with prefixes", "a::A::m::x b::B::m::x", twoExports + `
module main { import A as a
  import B as b
  action init = all { a::m::putM(0), b::m::putM(0) }
  val ok = a::m::x == 1 and b::m::x == 2 and a::seenA == 1 and b::seenB == 2 }`},

		// Constants.
		{"hidden constant through an export", "main::M::x", `
module A { const K: int
  import M(N = K).*
  val a = n }
module B { import A(K = 7).*
  export A.* }
module main { import M(N = 1).*
  import B.*
  action init = putM(0)
  val ok = N == 1 and x == 1 and a == 7 }`},
		{"constant that an instance leaves open", "main::a::A::Two::x", `
module Two { const P1: int
  const P2: int
  var x: int
  action start = x' = P1 * 10 + P2 }
module A { import Two(P1 = 1).*
  action begin = start }
module main { import A(P2 = 2) as a
  action init = a::begin
  val ok = a::P2 == 2 and a::P1 == 1 }`},
		{"constant of an imported module", "main::a::x", `
module A { import M.*
  const K: int
  action putA = putM(K) }
module main { val five = 5
  import A(N = 10, K = five) as a
  action init = a::putA
  val ok = a::N == 10 and a::K == 5 }`},
		// M is hidden in A, so N of A does not count here. Quint takes the last import.
		{"constant that another module hides", "main::M::x", `
module A { const K: int
  import M(N = K).*
  val a = n }
module main { import M(N = 1).*
  import A(K = 5).*
  action init = putM(0)
  val ok = N == 1 and n == 1 and x == 1 and a == 5 }`},
		{"meaning of names in a value", "x", `
module A { val k = 3
  val hid = k + 1
  import M(N = hid) as m
  val an = m::n }
module main { import A.*
  val k2 = 9
  import M(N = k2) as m
  var x: int
  action init = x' = 0
  val ok = an == 4 and m::n == 9 }`},
		{"value from another instance", "x", `
module main { import M(N = 1) as a
  import M(N = a::n + 1) as b
  var x: int
  action init = x' = 0
  val ok = b::n == 2 }`},
		{"value that is an operator", "x", `
module F { type Op = int => int
  const f: Op
  const g: (int, int) => int
  val r = f(3) + Set(1, 2).fold(0, g) }
module main { def inc(i) = i + 1
  import F(f = inc, g = (a, b) => a + b) as a
  import F(f = i => i * 2, g = iadd) as b
  var x: int
  action init = x' = 0
  val ok = a::r == 7 and b::r == 9 }`},
		{"value that is a constant", "x", `
module F { const f: int => int
  val r = f(3) }
module G { const g: int => int
  import F(f = g) as inner
  val s = inner::r }
module main { def inc(i) = i + 1
  import G(g = inc) as a
  var x: int
  action init = x' = 0
  val ok = a::s == 4 }`},
		// What does not depend on a copy can come from any.
		{"harmless definitions of two copies", "x", `
module T { const N: int
  pure def twice(i) = 2 * i
  pure def four = twice(2)
  val n = N }
module main { import T(N = 1).*
  import T(N = 2).*
  import T(N = 3) as t
  var x: int
  action init = x' = four
  val ok = twice(2) == x and t::n == 3 }`},
		{"types and variants of two copies", "x", `
module T { const N: int
  type Opt = None | Some(int)
  val n = N }
module main { import T(N = 1).*
  import T(N = 2) as t
  import T.None
  import T.Some
  var x: Opt
  action init = x' = Some(n + t::n)
  val ok = x == t::Some(3) and x != None }`},

		// Names inside expressions.
		{"a parameter hides nothing of another module", "x", `
module Y { val y = 1
  val z = 2 }
module B { import Y.*
  val b = y }
module main { import B.*
  import Y as t
  var x: int
  // y of module Y gets its name in the program from b, and then t::y is in the scope of y.
  def f(y) = b * 100 + t::y * 10 + y
  val g = Set(4).map(z => { val y = z { val y = y2(z) y + t::z } })
  def y2(z) = z
  action init = x' = 0
  val ok = f(3) == 113 and g == Set(6) }`},
		{"the same name again and again", "x", `
module main { var x: int
  def f(a) = { val b = a { def a(b) = b + 1 { val c = a(b) { val b = c { val a = b Set(a).map(b => b + a) } } } } }
  action init = x' = 0
  val ok = f(1) == Set(4) }`},
		{"used before it is defined", "t::x", `
module main { val ok = later == 1
  action init = t::putP(1)
  val later = t::x
  import P as t }`},

		// Files.
		{"files", "x", `== dir/main.qnt
module main { import B.* from "../lib/b"
  import P.* from "../lib/deep/p"
  action init = putP(1)
  val ok = seen == 1 and helper == 2 }
== lib/b.qnt
module Helper { val helper = 2 }
module B { import P.* from "./deep/p"
  import Helper.*
  export Helper.*
  val seen = x }
== lib/deep/p.qnt
module P { var x: int
  action putP(v) = x' = v }`},
		{"instance from a file", "main::a::x main::b::x", `== main.qnt
module main { import M(N = 1) as a from "m"
  import M(N = 2) as b from "./m"
  action init = all { a::putN, b::putN }
  val ok = a::x == 1 and b::x == 2 }
== m.qnt
module M { const N: int
  var x: int
  action putN = x' = N }`},
	} {
		t.Run(c.name, func(t *testing.T) {
			src := c.src
			if !strings.HasPrefix(src, "== ") {
				src = library + src
			}
			p, err := Load(write(t, src))
			if err != nil {
				t.Fatal(err)
			}
			m, err := p.Main("main")
			if err != nil {
				t.Fatal(err)
			}
			spec, names, err := flatten(p, m, "init", "ok", "not(ok)")
			if err != nil {
				t.Fatal(err)
			}
			slices.Sort(spec.Vars)
			if got := strings.Join(spec.Vars, " "); got != c.vars {
				t.Errorf("got the variables %s, want %s", got, c.vars)
			}
			r, err := check.Run(t.Context(), spec, check.Options{Init: names[0], Step: names[0], Invariants: names[1:2], Observations: names[2:]})
			if err != nil {
				t.Fatal(err)
			}
			if r.States != 1 || len(r.Violated)+len(r.Reached) > 0 {
				t.Errorf("%d states, violated: %v, reached: %v", r.States, r.Violated, r.Reached)
			}
		})
	}
}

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

// flatten makes a program for some conditions.
func flatten(p *Program, m *Module, conditions ...string) (*ir.Spec, []string, error) {
	p, err := p.With(m, nil, conditions)
	if err != nil {
		return nil, nil, err
	}
	return p.Flatten()
}

// TestFlattenMistakes checks what only shows when a program is made.
func TestFlattenMistakes(t *testing.T) {
	p, err := Load(write(t, library+`
module A { import M(N = 7) as m
  export m }
module main { import M as t
  import A.*
  var y: int
  val unused = t::n
  val bad = t::n
  val good = m::n + y }`))
	if err != nil {
		t.Fatal(err)
	}
	m, err := p.Main("main")
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct{ expr, want string }{
		{"bad", "main.qnt:9:16: [QNT500] Uninitialized const N. Use: import M(N=<value>).*"},
		{"t::n == 1", "main.qnt:9:16: [QNT500] Uninitialized const N"},
		{"nothing", `<expression "nothing">:1:1: [QNT404] Name 'nothing' not found`},
		{"good +", `<expression "good +">:1:7: [QNT000] expected an expression`},
		{"good good", `<expression "good good">:1:6: [QNT000] expected the end`},
		{"{ val a = a a }", `<expression "{ val a = a a }">:1:3: [QNT099] Found cyclic`},
		{"A", `<expression "A">:1:1: [QNT404] Name 'A' not found`},
		{"m::x", ""},
		{"good", ""},
		{"m::cur == y", ""},
	} {
		spec, names, err := flatten(p, m, c.expr)
		got := ""
		if err != nil {
			got = err.Error()
			got = got[max(0, strings.Index(got, "main.qnt")):]
		}
		if !strings.HasPrefix(got, c.want) || (got == "") != (c.want == "") {
			t.Errorf("%s: got %v, want %s", c.expr, err, c.want)
		}
		if err == nil && spec.Find(names[0]) != nil {
			t.Errorf("%s: %v", c.expr, spec.Find(names[0]))
		}
	}
	if _, err := p.Main("nothing"); err == nil {
		t.Error("found a module that is not there")
	}
}

func TestAssume(t *testing.T) {
	const ring = `
module Ring { const N: int
  const K: int
  assume enough = N <= K
  assume _ = N > 0
  var x: int
  action start = x' = N }
`
	for _, c := range []struct{ src, want string }{
		{ring + `module main { import Ring(N = 1, K = 2).*
  action init = start }`, ""},
		{ring + `module main { import Ring(N = 5, K = 2).*
  action init = start }`, "the assumption enough at main.qnt:4:3 for main::Ring is false"},
		{ring + `module main { import Ring(N = 1, K = 2) as a
  import Ring(N = 0, K = 2) as b
  action init = all { a::start, b::start } }`, "the assumption _ at main.qnt:5:3 for main::b is false"},
		// Nothing of b is in use.
		{ring + `module main { import Ring(N = 1, K = 2) as a
  import Ring(N = 0, K = 2) as b
  action init = a::start
  val other = b::N }`, ""},
		{`module main { pure val n = 1
  assume small = n < 1
  var x: int
  action init = x' = 0 }`, "the assumption small at main.qnt:2:3 is false"},
		{`module P { assume wrong = 1 > 2
  pure val one = 1 }
module main { import P.*
  var x: int
  action init = x' = one }`, "the assumption wrong at main.qnt:1:12 is false"},
		{`module main { var x: int
  assume zero = x == 0
  action init = x' = 0 }`, "the assumption zero at main.qnt:2:3: main.qnt:2:17: [QNT502] Variable x not set"},
	} {
		path := write(t, c.src)
		p, err := Load(path)
		if err != nil {
			t.Fatal(err)
		}
		m, err := p.Main("main")
		if err != nil {
			t.Fatal(err)
		}
		spec, names, err := flatten(p, m, "init")
		if err != nil {
			t.Fatal(err)
		}
		_, err = check.Run(t.Context(), spec, check.Options{Init: names[0], Step: names[0]})
		got := ""
		if err != nil {
			got = strings.ReplaceAll(err.Error(), filepath.Dir(path)+string(filepath.Separator), "")
		}
		if got != c.want {
			t.Errorf("%s\n got %q\nwant %q", c.src, got, c.want)
		}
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
			_, err := p.With(m, actions, nil)
			got := ""
			if err != nil {
				got = err.Error()
			}
			if !strings.HasSuffix(got, want) || (got == "") != (want == "") {
				t.Errorf("%s as the action %d: got %q, want %q", text, i, got, want)
			}
		}
		q, err := p.With(m, nil, []string{text})
		if err != nil {
			t.Errorf("%s as a property: %v", text, err)
		} else if q.Conditions[0].Action {
			t.Errorf("%s is no action", text)
		}
	}
}

// TestFlattenTogether makes several programs from one at the same time. The race detector would
// find a change of the shared part.
func TestFlattenTogether(t *testing.T) {
	p, err := Load(write(t, library+`
module main { import M(N = 7) as m
  val good = m::n }`))
	if err != nil {
		t.Fatal(err)
	}
	m, err := p.Main("main")
	if err != nil {
		t.Fatal(err)
	}
	refs := len(p.Refs)
	var wg sync.WaitGroup
	for range 4 {
		wg.Go(func() {
			if _, _, err := flatten(p, m, "good + 1", "m::x"); err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	if len(p.Refs) != refs {
		t.Errorf("%d names, there were %d", len(p.Refs), refs)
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
