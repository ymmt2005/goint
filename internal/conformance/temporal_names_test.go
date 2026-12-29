package conformance

import (
	"fmt"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/specgen"
)

// named has properties that are written with names, arguments, local definitions, lambdas and instances. Each one comes with the same without them, and with another one that has another answer
// where a name could stand for the wrong thing.
var named = []struct {
	is, plain, want string
}{
	// always and eventually look through a name for orKeep and mustChange.
	{"always(grows)", "always((next(x) == x + 1 or next(x) == 0).orKeep(x))", Holds},
	{"{ temporal c = (next(x) == 0).orKeep(x)  always(c) }", "always((next(x) == 0).orKeep(x))", Violated},
	{"always({ val low = 1  (next(x) >= low).orKeep(x) })", "always((next(x) >= 1).orKeep(x))", Violated},
	{"globally((next(x) >= 0).orKeep(x))", "always((next(x) >= 0).orKeep(x))", Holds},
	{"going implies eventually({ temporal c = back.mustChange(x)  c })", "going implies eventually(back.mustChange(x))", Holds},
	// A built-in operator, a definition and a lambda as an argument.
	{"apply(always, x <= 3)", "always(x <= 3)", Holds},
	{"apply(always, x <= 2)", "always(x <= 2)", Violated},
	{"apply(globally, x <= 3)", "always(x <= 3)", Holds},
	{"apply(globally, x <= 2)", "always(x <= 2)", Violated},
	{"apply(p => not(always(p)), x <= 2)", "not(always(x <= 2))", Violated},
	{"going implies apply(p => not(always(p)), x <= 2)", "going implies not(always(x <= 2))", Holds},
	{"going implies apply({ val two = x == 2  p => eventually(two) and always(p) }, x <= 3)", "going implies eventually(x == 2) and always(x <= 3)", Holds},
	{"applyAgain(globally, x <= 3)", "always(x <= 3)", Holds},
	{"applyAgain(globally, x <= 2)", "always(x <= 2)", Violated},
	{"applyAgain({ temporal unused = always(x > 0)  p => p }, x <= 2) and applyAgain(globally, x <= 3)", "x <= 2 and always(x <= 3)", Holds},
	{"apply(late, x <= 2) and apply(always, x <= 3)", "x <= 2 and always(x <= 3)", Holds},
	{"apply(renamed, x <= 3)", "always(x <= 3)", Holds},
	{"apply(renamed, x <= 2)", "always(x <= 2)", Violated},
	{"always(x <= 3) and Set(3).forall({ temporal unused = always(x > 0)  i => x < i })", "always(x <= 3) and x < 3", Holds},
	{"Set(1, 2).forall({ temporal t = eventually(x == 5)  i => t or always(x < 5 * i) })", "always(x < 5)", Holds},
	// The same definition with other arguments is another formula.
	{"going implies reaches(2) and reaches(3)", "going implies eventually(x == 2) and eventually(x == 3)", Holds},
	{"going implies reaches(2) and reaches(4)", "going implies eventually(x == 2) and eventually(x == 4)", Violated},
	{"going implies Set(1, 2, 3).forall(i => reaches(i))", "going implies eventually(x == 1) and eventually(x == 2) and eventually(x == 3)", Holds},
	{"going implies Set(1, 2, 4).forall(i => reaches(i))", "going implies eventually(x == 4)", Violated},
	// The same expression inside of several quantifiers.
	{"{ val c = x <= 3  Set(1, 2).forall(i => always(c)) and always(c) }", "always(x <= 3)", Holds},
	{"{ val c = x <= 3  always(c) and Set(1, 2).forall(i => always(c) and Set(5, 6).exists(j => always(c) and always(x < i + j))) }", "always(x <= 3)", Holds},
	{"{ val c = x <= 3  Set(1, 2).forall(i => always(c) and Set(1, 2).exists(j => always(c) and always(x < i + j))) }", "always(x < 3)", Violated},
	{"Set(1, 2).forall(i => { val c = x < i + 2  Set(8, 9).forall(j => always(c or x == j - 5)) })", "always(x < 3 or x == 3) and always(x < 3 or x == 4)", Violated},
	// The same expression as an action and as a condition of several kinds.
	{"fairAndOnly(up)", "weakFair(up, x) implies always(up.orKeep(x))", Violated},
	{"fairAndOnly(step)", "weakFair(step, x) implies always(step.orKeep(x))", Holds},
	{"{ val c = x < 3  always(eventually(c)) and always(c.orKeep(x)) }", "always(eventually(x < 3)) and always((x < 3).orKeep(x))", Violated},
	{"{ temporal c = next(x) <= 3  always(c.orKeep(x)) and eventually(x == 0) }", "always((next(x) <= 3).orKeep(x))", Holds},
	{"always(upAgain.orKeep(x))", "always(up.orKeep(x))", Violated},
	{"always(upAgain.orKeep(x)) or eventually(x == 3)", "always(up.orKeep(x)) or eventually(x == 3)", Holds},
	{"always(either(up, back).orKeep(x))", "always((up or back).orKeep(x))", Holds},
	{"always(either(up, up).orKeep(x))", "always(up.orKeep(x))", Violated},
	{"always(not(either(up, back)).orKeep(x))", "always(not(up or back).orKeep(x))", Violated},
	{"always(enabled(jump).orKeep(x))", "always(enabled(x' = 9))", Holds},
	// What enabled asks about is an action, also if it comes by a name into a condition on a step.
	{"always((next(x) >= 0 and can(jump)).orKeep(x))", "always((next(x) >= 0 and enabled(x' = 9)).orKeep(x))", Holds},
	{"always((next(x) >= 0 and can(back)).orKeep(x))", "always((next(x) >= 0 and enabled(back)).orKeep(x))", Violated},
	{"always((up or can(back)).orKeep(x))", "always((up or enabled(back)).orKeep(x))", Holds},
	{"always((next(x) != 0 or apply(can, back)).orKeep(x))", "always((next(x) != 0 or enabled(back)).orKeep(x))", Holds},
	{"always((next(x) != 0 or { action b = back  enabled(b) }).orKeep(x))", "always((next(x) != 0 or enabled(back)).orKeep(x))", Holds},
	{"always((next(x) == 0 or { action b = back  enabled(b) }).orKeep(x))", "always((next(x) == 0 or enabled(back)).orKeep(x))", Violated},
	{"always((next(x) != 0 or apply(enabled, back)).orKeep(x))", "always((next(x) != 0 or enabled(back)).orKeep(x))", Holds},
	{"always((back or { action b = back  not(enabled(b)) and not(b) }).orKeep(x))", "always((back or not(enabled(back)) and not(back)).orKeep(x))", Holds},
	{"going implies eventually((x == 2 and can(up)).mustChange(x))", "going implies eventually((x == 2 and enabled(up)).mustChange(x))", Holds},
	{"always((enabled(up) iff x < 3).orKeep(x)) and always((up iff next(x) == x + 1).orKeep(x))", "always(true)", Holds},
	{"always((up and next(x) == x).orKeep(x))", "always(up.orKeep(x) ) and always((next(x) == x).orKeep(x))", Violated},
	// next is about the value of an expression in the next state, also after a part that is about one state.
	{"always((x >= 0 and { val c = x + 1  next(c) <= 4 and next(c) != c }).orKeep(x))", "always((next(x) <= 3 and next(x) != x).orKeep(x))", Holds},
	{"always((x >= 0 and { val c = x + 1  next(c) == c }).orKeep(x))", "always((next(x) == x).orKeep(x))", Violated},
	{"always((x >= 0 and nextIs(x + 1, 2)).orKeep(x))", "always((next(x) == 1).orKeep(x))", Violated},
	{"always((x >= 0 and (nextIs(x + 1, 1) or nextIs(x, x + 1))).orKeep(x))", "always((next(x) == 0 or next(x) == x + 1).orKeep(x))", Holds},
	{"always(not(x > 2 and up).orKeep(x))", "always((x <= 2 or next(x) == 0).orKeep(x))", Holds},
	// Two instances of a module.
	{"low::fits", "always(true)", Holds},
	{"high::fits", "always(false)", Violated},
	{"low::fits and high::fits", "always(false)", Violated},
	{"low::fits and not(high::fits)", "not(always(false))", Holds},
	{"going implies low::ends(x) and high::ends(x - 3)", "going implies always(eventually(x == 1)) and always(eventually(x == 7))", Violated},
	{"going implies low::ends(x) and high::ends(x + 3)", "going implies always(eventually(x == 1)) and always(eventually(x == 1))", Holds},
	// This is quick only if a name in a condition keeps its value, and so does an argument, also if it comes from a temporal definition.
	{"always({ val a = x  " + doubled(40) + "  b40 >= 0 })", "always(x >= 0)", Holds},
	{"always((next(x) >= 0 and { val a = x  " + doubled(40) + "  b40 >= 0 }).orKeep(x))", "always(x >= 0)", Holds},
	{"alwaysMany(x + 1)", "always(x >= 0)", Holds},
}

// doubled defines b1 as 2 * a, and so on.
func doubled(n int) string {
	var b strings.Builder
	before := "a"
	for i := range n {
		name := fmt.Sprintf("b%d", i+1)
		b.WriteString("  val " + name + " = " + before + " + " + before)
		before = name
	}
	return b.String()
}

// twice has definitions that call each other twice.
func twice(n int) string {
	var b strings.Builder
	for i := range n {
		fmt.Fprintf(&b, "  def twice%d(n) = twice%d(n) + twice%[2]d(n)\n", i+1, i)
	}
	return b.String()
}

var namedModules = `module limited {
  const K: int
  temporal fits = always(K < 4)
  temporal ends(e) = always(eventually(e == K - 1))
}
module main {
  import limited(K = 2) as low
  import limited(K = 5) as high
  var x: int
  action init = x' = 0
  action up = all { x < 3, x' = x + 1 }
  action back = all { x == 3, x' = 0 }
  action step = any { up, back }
  action jump = x' = 9
  action either(A, B) = any { A, B }
  temporal upAgain = up
  def twice0(n) = n
` + twice(40) + `  temporal alwaysMany(v) = always(twice40(v) >= 0)
  temporal going = weakFair(step, x)
  temporal can(A) = enabled(A)
  temporal grows = (next(x) == x + 1 or next(x) == 0).orKeep(x)
  temporal globally(p) = always(p)
  temporal apply(f, p) = f(p)
  temporal late = { temporal unused = always(x > 0)  p => p }
  temporal renamed = { temporal unused = always(x > 0)  globally }
  temporal applyAgain(f, p) = apply(f, p)
  temporal reaches(v) = eventually(x == v)
  temporal nextIs(e, v) = next(e) == v
  temporal fairAndOnly(A) = weakFair(A, x) implies always(A.orKeep(x))
`

// TestNamesInProperties checks that a name in a property stands for its expression.
func TestNamesInProperties(t *testing.T) {
	for _, c := range named {
		for _, property := range []string{c.is, c.plain} {
			p, main, err := specgen.Load(map[string]string{"main.qnt": namedModules + "  temporal property = " + property + "\n}"})
			if err != nil {
				t.Errorf("%s: %v", property, err)
				continue
			}
			if got, err := decide(t.Context(), p, main, "step", "property"); err != nil || got != c.want {
				t.Errorf("%s: goint says %s: %v, want %s", property, got, err, c.want)
			}
		}
	}
}
