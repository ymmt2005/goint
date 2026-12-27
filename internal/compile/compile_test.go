package compile

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
)

// conditions makes a program without actions.
func conditions(p *resolve.Program, m *resolve.Module, conditions ...string) (*core.Program, error) {
	return Module(p, m, nil, conditions)
}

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
			p, err := resolve.Load(write(t, src))
			if err != nil {
				t.Fatal(err)
			}
			m, err := p.Main("main")
			if err != nil {
				t.Fatal(err)
			}
			program, err := Module(p, m, []string{"init", "init"}, []string{"ok", "not(ok)"})
			if err != nil {
				t.Fatal(err)
			}
			var vars []string
			for _, v := range program.Vars {
				vars = append(vars, v.Name)
			}
			slices.Sort(vars)
			if got := strings.Join(vars, " "); got != c.vars {
				t.Errorf("got the variables %s, want %s", got, c.vars)
			}
			r, err := check.Run(t.Context(), program, check.Options{Invariants: []int{2}, Observations: []int{3}})
			if err != nil {
				t.Fatal(err)
			}
			if r.States != 1 || len(r.Violated)+len(r.Reached) > 0 {
				t.Errorf("%d states, violated: %v, reached: %v", r.States, r.Violated, r.Reached)
			}
		})
	}
}

// TestProgramMistakes checks what only shows when a program is made.
func TestProgramMistakes(t *testing.T) {
	p, err := resolve.Load(write(t, library+`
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
		{"bad == 1", "main.qnt:9:16: [QNT500] Uninitialized const N. Use: import M(N=<value>).*"},
		{"t::n == 1", "main.qnt:9:16: [QNT500] Uninitialized const N"},
		{"nothing", `<expression "nothing">:1:1: [QNT404] Name 'nothing' not found`},
		{"good +", `<expression "good +">:1:7: [QNT000] expected an expression`},
		{"good good", `<expression "good good">:1:6: [QNT000] expected the end`},
		{"{ val a = a a }", `<expression "{ val a = a a }">:1:3: [QNT099] Found cyclic`},
		{"A", `<expression "A">:1:1: [QNT404] Name 'A' not found`},
		{"m::x == 0", ""},
		{"good == 0", ""},
		{"m::cur == y", ""},
	} {
		_, err := conditions(p, m, c.expr)
		got := ""
		if err != nil {
			got = err.Error()
			got = got[max(0, strings.Index(got, "main.qnt")):]
		}
		if !strings.HasPrefix(got, c.want) || (got == "") != (c.want == "") {
			t.Errorf("%s: got %v, want %s", c.expr, err, c.want)
		}
	}
	if _, err := p.Main("nothing"); err == nil {
		t.Error("found a module that is not there")
	}
}

// TestVariables checks that a state has all variables of the main module, and those of an instance that a definition of it mentions, also if no action does. Then goint can say
// that nothing sets them.
func TestVariables(t *testing.T) {
	const lib = "module lib { var z: int\n  action go = z' = 1\n  val same = 1 }\n"
	for body, want := range map[string]string{
		"var x: int\n  action init = x' = 0":                                        "x",
		"var x: int\n  var y: int\n  action init = x' = 0":                          "x y",
		"import lib as l\n  var x: int\n  action init = x' = 0":                     "x",
		"import lib as l\n  var x: int\n  action init = x' = 0\n  val a = l::z":     "x l::z",
		"import lib as l\n  var x: int\n  action init = x' = 0\n  val a = l::same":  "x",
		"import lib as l\n  var x: int\n  action init = x' = 0\n  action a = l::go": "x l::z",
	} {
		p, err := resolve.Load(write(t, lib+"module main {\n  "+body+"\n}"))
		if err != nil {
			t.Fatal(err)
		}
		m, err := p.Main("main")
		if err != nil {
			t.Fatal(err)
		}
		program, err := Module(p, m, []string{"init"}, nil)
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for _, v := range program.Vars {
			got = append(got, v.Name)
		}
		if strings.Join(got, " ") != want {
			t.Errorf("%s: the variables are %v, want %s", body, got, want)
		}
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
		// Only the name of an operator is in use.
		{`module P { assume wrong = 1 > 2
  pure def id(k) = k }
module main { import P.*
  var x: int
  pure def ap(f, k) = f(k)
  action init = x' = ap(id, 1) }`, "the assumption wrong at main.qnt:1:12 is false"},
		{`module main { var x: int
  assume zero = x == 0
  action init = x' = 0 }`, "the assumption zero at main.qnt:2:3: main.qnt:2:17: [QNT502] Variable x not set"},
	} {
		path := write(t, c.src)
		p, err := resolve.Load(path)
		if err != nil {
			t.Fatal(err)
		}
		m, err := p.Main("main")
		if err != nil {
			t.Fatal(err)
		}
		program, err := Module(p, m, []string{"init", "init"}, nil)
		if err != nil {
			t.Fatal(err)
		}
		_, err = check.Run(t.Context(), program, check.Options{})
		got := ""
		if err != nil {
			got = strings.ReplaceAll(err.Error(), filepath.Dir(path)+string(filepath.Separator), "")
		}
		if got != c.want {
			t.Errorf("%s\n got %q\nwant %q", c.src, got, c.want)
		}
	}
}

// TestProgramsTogether makes several programs from one at the same time. The race detector would
// find a change of the shared part.
func TestProgramsTogether(t *testing.T) {
	p, err := resolve.Load(write(t, library+`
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
			if _, err := conditions(p, m, "good + 1 == 0", "m::x == 0"); err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	if len(p.Refs) != refs {
		t.Errorf("%d names, there were %d", len(p.Refs), refs)
	}
}
