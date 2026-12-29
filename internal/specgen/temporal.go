package specgen

import (
	"fmt"
	"math/rand/v2"
	"strings"
)

// Temporal is a small spec with random temporal properties. It has at most six states, so that all short behaviors can be tried.
type Temporal struct {
	head string
	// Names are those of the properties.
	Names []string
	texts map[string]string
}

// Text writes the spec with some of its properties.
func (t *Temporal) Text(names ...string) string {
	var b strings.Builder
	b.WriteString(t.head)
	for _, n := range names {
		fmt.Fprintf(&b, "  temporal %s = %s\n", n, t.texts[n])
	}
	b.WriteString("}\n")
	return b.String()
}

// temporalActions are the actions that a formula can name, with an argument if it needs one. The first ones assign to all variables.
var temporalActions = []string{"a0", "a1", "a2", "step", "pick(%d)", "onlyX", "onlyB"}

// NewTemporal writes a spec with some properties, each with formulas up to a depth in each other. TLC should understand most of them.
func NewTemporal(seed uint64, properties, depth int) *Temporal {
	g := &temporals{rand.New(rand.NewPCG(seed, 3))}
	var b strings.Builder
	b.WriteString("module main {\n  var x: int\n  var b: bool\n  val vars = (x, b)\n  val isTwo = x == 2\n")
	b.WriteString("  temporal soon(p, v, k) = eventually(p and v >= k)\n  def above(v, k) = v > k\n  temporal rises(v) = next(v) > v\n")
	fmt.Fprintf(&b, "  action init = %s\n", g.one("all { x' = 0, b' = false }", "all { x' = 1, b' = true }", "{ nondet k = Set(0, 2).oneOf()  all { x' = k, b' = false } }"))
	for i := range 3 {
		fmt.Fprintf(&b, "  action a%d = all { %s, x' = %s, b' = %s }\n", i, g.guard(), g.number(), g.boolean())
	}
	fmt.Fprintf(&b, "  action pick(k) = all { x == k, x' = %s, b' = %s }\n", g.number(), g.boolean())
	// These leave a variable open.
	fmt.Fprintf(&b, "  action onlyX = all { %s, x' = %s }\n  action onlyB = all { %s, b' = %s }\n", g.guard(), g.number(), g.guard(), g.boolean())
	fmt.Fprintf(&b, "  action step = %s\n", g.one("any { a0, a1 }", "any { a0, a1, a2 }", "any { a0, pick(1) }", "{ nondet k = Set(0, 1).oneOf()  any { a0, pick(k) } }", "a1"))
	t := &Temporal{head: b.String(), texts: map[string]string{}}
	for i := range properties {
		n := fmt.Sprintf("p%d", i)
		t.Names = append(t.Names, n)
		p := g.formula(depth, nil)
		if g.IntN(2) == 0 {
			// This is how people write them. Without fairness, most properties are false.
			p = fmt.Sprintf("(%s) implies (%s)", g.fairness(), p)
		}
		t.texts[n] = p
	}
	return t
}

type temporals struct{ *rand.Rand }

func (g *temporals) one(of ...string) string { return of[g.IntN(len(of))] }

func (g *temporals) guard() string {
	return g.one("true", "true", "x < 2", "x > 0", "x == 1", "b", "not(b)", "x != 1 or b")
}

func (g *temporals) number() string {
	return g.one("(x + 1) % 3", "(x + 1) % 3", "x", "0", "if (b) 0 else x", "if (x == 2) 2 else x + 1", "2")
}

func (g *temporals) boolean() string {
	return g.one("b", "not(b)", "x == 1", "true", "false")
}

// condition is about one state. bound are the names of integers around it.
func (g *temporals) condition(bound []string) string {
	k := fmt.Sprint(g.IntN(3))
	if len(bound) > 0 && g.IntN(2) == 0 {
		k = bound[g.IntN(len(bound))]
	}
	switch g.IntN(9) {
	case 0, 1:
		return "x == " + k
	case 2:
		return "b"
	case 3:
		return "above(x, " + k + ")"
	case 4:
		return "isTwo"
	case 5:
		return fmt.Sprintf("enabled(%s)", g.action(bound))
	case 6:
		return fmt.Sprintf("Set(0, x).exists(i => i == %s)", k)
	case 7:
		return fmt.Sprintf("{ val y = x + 1  y > %s }", k)
	}
	return "x <= " + k
}

func (g *temporals) action(bound []string) string {
	a := g.one(temporalActions...)
	if strings.Contains(a, "%d") {
		if len(bound) > 0 {
			return strings.Replace(a, "%d", bound[g.IntN(len(bound))], 1)
		}
		return fmt.Sprintf(a, g.IntN(3))
	}
	return a
}

// watched are the variables that must change, or must not.
func (g *temporals) watched(a string) string {
	switch a {
	case "onlyX":
		return "x"
	case "onlyB":
		return "b"
	}
	return g.one("vars", "vars", "(x, b)", "x", "b")
}

func (g *temporals) fair(bound []string) string {
	a := g.action(bound)
	return fmt.Sprintf("%s(%s, %s)", g.one("weakFair", "weakFair", "strongFair"), a, g.watched(a))
}

func (g *temporals) fairness() string {
	switch g.IntN(7) {
	case 0:
		return fmt.Sprintf("%s and %s", g.fair(nil), g.fair(nil))
	case 3, 4:
		// Weak fairness of the step keeps the system going, so that an action can be possible again and again, but not all the time.
		a := g.one("a0", "a1", "pick(1)", "pick(2)")
		return fmt.Sprintf("weakFair(step, vars) and strongFair(%s, %s)", a, g.watched(a))
	case 1:
		return "Set(0, 1).forall(i => " + g.fair([]string{"i"}) + ")"
	case 2:
		return "strongFair(step, vars)"
	}
	return g.fair(nil)
}

// step is a condition about a step.
func (g *temporals) step(bound []string) string {
	a := g.action(bound)
	switch g.IntN(7) {
	case 0:
		return "next(x) >= x"
	case 1:
		return "rises(x)"
	case 2:
		return fmt.Sprintf("not(%s)", a)
	case 3:
		return fmt.Sprintf("%s implies next(%s)", g.condition(bound), g.one("b", "isTwo", "x > 0", "above(x, 1)"))
	case 4:
		return "Set(0, 1).exists(j => " + g.action(append(bound, "j")) + ")"
	case 5:
		return fmt.Sprintf("{ val y = x  next(y) != y + 1 or %s }", a)
	}
	return a
}

func (g *temporals) change(bound []string) string {
	return fmt.Sprintf("(%s).mustChange(%s)", g.step(bound), g.one("vars", "x", "b", "(x, b)"))
}

func (g *temporals) formula(depth int, bound []string) string {
	if depth == 0 {
		return g.condition(bound)
	}
	p := func() string { return "(" + g.formula(depth-1, bound) + ")" }
	switch g.IntN(16) {
	case 0, 1:
		return "always" + p()
	case 2, 3:
		return "eventually" + p()
	case 4:
		return p() + " leadsTo " + p()
	case 5:
		return "not" + p()
	case 6:
		return p() + " and " + p()
	case 7:
		return p() + " or " + p()
	case 8:
		return p() + " implies " + p()
	case 9:
		return fmt.Sprintf("always((%s).orKeep(%s))", g.step(bound), g.one("vars", "x", "b", "(x, b)"))
	case 10:
		return "eventually(" + g.change(bound) + ")"
	case 11:
		return g.fair(bound)
	case 12:
		i := fmt.Sprintf("i%d", len(bound))
		return fmt.Sprintf("Set(0, %d).%s(%s => %s)", 1+g.IntN(2), g.one("forall", "exists"), i, g.formula(depth-1, append(bound, i)))
	case 13:
		return fmt.Sprintf("soon(%s, %s, %d)", g.condition(bound), g.one("x", "x + 1", "2 - x"), g.IntN(3))
	case 14:
		if g.IntN(2) == 0 {
			// TLC has an answer for this form, but not for the eventually alone.
			return "always(eventually(" + g.change(bound) + "))"
		}
		return "always(eventually" + p() + ")"
	}
	return "eventually(always" + p() + ")"
}
