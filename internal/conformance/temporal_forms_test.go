package conformance

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/specgen"
)

// nameForms are the ways to give the name y to an expression, which comes last.
var nameForms = []string{
	"{ val y = %[2]s  %[1]s }", "{ def y = %[2]s  %[1]s }", "{ temporal y = %[2]s  %[1]s }", "{ val z = %[2]s  val y = z  %[1]s }", "{ temporal z = %[2]s  temporal y = z  %[1]s }",
	"{ def f(n) = %[2]s  val y = f(1)  %[1]s }", "{ temporal f(y) = %[1]s  f(%[2]s) }", "call(y => %[1]s, %[2]s)",
}

// stepUses are true in each step if y stands for x + 0, and stateUses in each behavior.
var (
	stepUses  = []string{"next(y) == y + 1", "next(y) == x + 1", "next(x) == y + 1", "next(y + 1) > next(y)", "enabled(all { y == x, x < 3, up }) and next(y) != y", "{ temporal ny = next(y)  ny > y }", "{ val k = y  next(k) > k }", "after(y) > y", "afterBlock(y) > y", "afterCall(y) > y"}
	stateUses = []string{"always(y >= 0)", "always((next(y) == y + 1).orKeep(x))", "enabled(all { y == x, up })", "not(always(y < 0))", "{ temporal k = always(y >= 0)  k }", "{ val k = y  always((next(k) > k).orKeep(x)) }"}
)

// carriers pass on whether something is true. The ones in droppers are true whatever it is.
var (
	carriers = []string{
		"same(%s)", "sameVal(%s)", "sameDef(%s)", "sameCall(%s)", "sameTemporal(%s)", "sameNested(%s)", "sameLambda(%s)", "sameName(%s)", "sameBlock(%s)", "call(same, %s)", "call(sameVal, %s)", "call(b => b, %s)", "call({ val k = 1  b => b }, %s)",
		"{ temporal k = %s  k }", "{ temporal k(n) = %s  k(1) }", "{ temporal k = %s  same(k) }", "{ temporal k = %s  temporal l = k  l }", "not(not(%s))", "and { true, %s }", "(false or %s)", "(true implies %s)", "Set(1).forall(n => %s)", "Set(1).exists(n => %s)",
	}
	// These are only for conditions on a step.
	stepCarriers = []string{
		"(if (%s) true else false)", "Set(%s).exists(b => b)", "[%s].nth(0)", "Map(1 -> %s).get(1)", "(match (if (%s) Some(1) else None) { | Some(n) => true | None => false })",
		"Set(%s).fold(true, (acc, e) => acc and e)", "Set(1).fold(true, (acc, e) => acc and %s)", "[1, 2].foldl(true, (acc, e) => acc and %s)", "[1].foldr(%s, (e, acc) => acc)",
		"pickIf(%s)", "pickValue(%s)", "pickAfter(%s)", "pickName(%s)", "pickNested(%s)",
	}
	droppers     = []string{"dropVal(%s)", "dropDef(%s)", "dropCall(%s)", "dropTemporal(%s)", "dropNested(%s)", "dropLambda(%s)", "dropBlock(%s)", "dropOperator(%s)", "dropTemporalOperator(%s)", "dropNestedOperator(%s)", "call(dropVal, %s)", "call(b => true, %s)", "{ temporal k = %s  true }", "{ temporal k(n) = %s  true }"}
	stepDroppers = []string{"dropPick(%s)", "Set(%s).forall(b => true)", "Set(%s).size() == 1"}
)

const formsModule = `module main {
  type Option = Some(int) | None
  var x: int
  action init = x' = 0
  action up = all { x < 3, x' = x + 1 }
  temporal call(f, p) = f(p)
  temporal after(n) = next(n)
  temporal afterBlock(n) = { temporal k = next(n)  k }
  temporal afterCall(n) = { temporal k(m) = after(m)  k(n) }
  def same(p) = p
  def sameVal(p) = { val k = p  k }
  def sameDef(p) = { def k = p  k }
  def sameCall(p) = { def k(n) = p  k(1) }
  temporal sameTemporal(p) = { temporal k = p  k }
  def sameNested(p) = { val k = p  val l = k  same(l) }
  def sameLambda(p) = { val k = p  Set(1).forall(n => k) }
  def sameName = p => p
  temporal callTrue(f) = f(true)
  temporal sameBlock(p) = callTrue({ val k = p  b => k })
  def dropVal(p) = { val k = p  true }
  def dropDef(p) = { def k = p  true }
  def dropCall(p) = { def k(n) = p  true }
  temporal dropTemporal(p) = { temporal k = p  true }
  def dropNested(p) = { val k = p  val l = k  dropVal(l) }
  def dropLambda(p) = { val k = p  Set(1).forall(n => true) }
  temporal dropBlock(p) = callTrue({ val k = p  b => true })
  def dropOperator(p) = { def k = { val l = p  n => l and x > n }  true }
  temporal dropTemporalOperator(p) = { temporal k = { val l = p  n => l and x > n }  true }
  temporal dropNestedOperator(p) = { temporal k = { def l(m) = p  { val o = l(1)  n => o } }  true }
  action pickIf(p) = { nondet i = (if (p) Set(1) else Set()).oneOf()  true }
  action pickValue(p) = { nondet i = Set(p).oneOf()  i and true }
  action pickAfter(p) = { nondet i = Set(1).oneOf()  all { i > 0, p } }
  action pickName(p) = { val s = if (p) Set(1) else Set()  nondet i = s.oneOf()  i > 0 }
  action pickNested(p) = { nondet i = Set(1).oneOf()  nondet j = (if (p) Set(i) else Set()).oneOf()  true }
  action dropPick(p) = { nondet i = Set(p).oneOf()  true }
  temporal first(p, q) = p
  temporal dropGiven(f) = { temporal k = f(x)  true }
  temporal unused = { temporal k = next(x) > x  temporal l = k  true }
  temporal unusedCall(n) = { temporal k = next(n) > n  true }
  temporal later = next(x) > x
  temporal unusedChain(n) = { temporal k = later  unusedCall(n) }
  action upUnused = { temporal k = next(x) > x  up }
  action upUnusedCall = { temporal k(n) = next(n) > n  temporal l = k(x)  up }
  action give(v, n) = v' = n
  def dropAny(p) = true
  run twice = up.then(up)
  run ran(n) = up.then(all { n >= 0, up })
`

// TestFormsOfNames combines each way to define a name with each use of it, and with two ways to pass on the result, also to where nothing uses it. goint decides whether names stand for expressions before it translates a property, and a place that it
// overlooks could make next(y) the same as y.
func TestFormsOfNames(t *testing.T) {
	stepUses, stateUses := slices.Clone(stepUses), slices.Clone(stateUses)
	for _, drop := range droppers {
		// Nothing uses these. In the other kind of property, they would have a value.
		stepUses = append(stepUses, fmt.Sprintf(drop, "always(y > 0)")+" and next(y) == y + 1")
		stateUses = append(stateUses, fmt.Sprintf(drop, "next(y) > y"))
	}
	for _, kind := range []struct {
		name, property    string
		uses, same, drops []string
	}{
		{"step", "always((%s).orKeep(x))", stepUses, slices.Concat(carriers, stepCarriers), slices.Concat(droppers, stepDroppers)},
		{"state", "always(x >= 0) and (%s)", stateUses, carriers, droppers},
	} {
		all := slices.Concat([]string{"%s"}, kind.same, kind.drops)
		for _, outer := range all {
			t.Run(kind.name+" "+outer, func(t *testing.T) {
				t.Parallel()
				for _, inner := range all {
					if strings.HasPrefix(outer, "pickName") && (strings.HasPrefix(inner, "pick") || strings.HasPrefix(inner, "dropPick")) {
						// This would be a nondet in the value of a val.
						continue
					}
					names, uses := nameForms, kind.uses
					if outer != "%s" && inner != "%s" {
						// The first ones are enough to see whether something overlooks a name.
						names, uses = names[:3], uses[:1]
					}
					var texts []string
					for _, name := range names {
						for _, use := range uses {
							if strings.Contains(name, "temporal y =") && (strings.Contains(use, "enabled(all { y") || strings.Contains(use, "val k = y")) {
								// A temporal definition cannot be there.
								continue
							}
							is := fmt.Sprintf(outer, fmt.Sprintf(inner, fmt.Sprintf(name, use, "x + 0")))
							texts = append(texts, is, "not("+is+")")
						}
					}
					tryForms(t, kind.property, texts)
				}
			})
		}
	}
}

// TestValueOnlyInNext has an expression without a value in the current state, where only next uses it. However it gets its name, this is no mistake.
func TestValueOnlyInNext(t *testing.T) {
	var texts []string
	for _, name := range nameForms {
		for _, use := range []string{"next(y) == 1", "after(y) == 1", "afterBlock(y) == 1", "afterCall(y) == 1", "next(y + 1) == 2", "after(y + 1) == 2", "{ temporal k = y  next(k) == 1 }", "same(next(y) == 1)", "same(after(y) == 1)", "Set(1).forall(n => next(y) == n)"} {
			is := "(x == 0 implies " + fmt.Sprintf(name, use, "Map(1 -> 1, 2 -> 2, 3 -> 3).get(x)") + ")"
			texts = append(texts, is, "not("+is+")")
		}
	}
	tryForms(t, "always((%s).orKeep(x))", texts)
}

// TestUnusedNext has a next that nothing uses, where one that something uses would be a mistake.
func TestUnusedNext(t *testing.T) {
	for _, property := range []string{"always(x >= 0 and (%s))", "always(enabled({ temporal u = %s  up }) or x >= 3)", "weakFair({ temporal u = %s  up }, x) implies always(x >= 0)", "always((x < 3 implies enabled({ temporal u = %s  up })).orKeep(x))"} {
		t.Run(property, func(t *testing.T) {
			t.Parallel()
			var texts []string
			for _, drop := range slices.Concat(droppers, []string{"unused", "unusedCall(x)", "unusedChain(x)", "dropGiven(next)", "dropGiven(n => next(n) > n)", "first(true, %s)"}) {
				for i, name := range nameForms {
					if !strings.Contains(drop, "%s") {
						if i == 0 {
							texts = append(texts, drop)
						}
						continue
					}
					texts = append(texts, fmt.Sprintf(drop, fmt.Sprintf(name, "next(y) > y", "x + 0")), fmt.Sprintf(name, fmt.Sprintf(drop, "next(y) > y"), "x + 0"))
				}
			}
			tryAll(t, property, texts, func(int) bool { return false })
		})
	}
	// The step can have it, too, and then goint translates it before any property.
	for _, step := range []string{"up", "upUnused", "upUnusedCall"} {
		p, main, err := specgen.Load(map[string]string{"main.qnt": formsModule + "  temporal p = always(enabled(upUnused) or x >= 3) and always(enabled(upUnusedCall) or x >= 3)\n}"})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := compile.Temporal(p, main, []string{"init", step}, nil, []string{"p"}); err != nil {
			t.Errorf("with the step %s: %v", step, err)
		}
	}
}

// TestAssignedInNext assigns to a parameter that stands for a variable, with and without a next around it.
func TestAssignedInNext(t *testing.T) {
	var texts []string
	for _, form := range []string{"%s(all { v < 3, v' = v + 1 })", "%s(all { v < 3, give(v, v + 1) })", "%s(all { v < 3, any { v' = v + 1, v' = 0 } })", "%s({ action a(w) = all { w < 3, w' = w + 1 }  a(v) })", "%s({ action a(f) = f(v)  all { v < 3, a(w => give(w, 1)) } })"} {
		for _, call := range []string{"{ temporal can(v) = %s  can(x) }", "{ temporal can(v) = %s  temporal can2(w) = can(w)  can2(x) }", "call(v => %s, x)", "{ temporal can(v) = %s  can({ x }) }"} {
			// up makes a step from 0, 1 and 2, so x is 1 to 3 in the next state.
			now, next := fmt.Sprintf(call, fmt.Sprintf(form, "enabled")), fmt.Sprintf(call, "next("+fmt.Sprintf(form, "enabled")+")")
			texts = append(texts, now, "not("+now+")", next+" iff next(x) < 3", next)
		}
	}
	tryForms(t, "always((%s).orKeep(x))", texts)
}

// TestNamesAndRuns uses a name after a then, an expect or a reps. This is another state, as after a next, but no property can have such a run. So it is a mistake if something uses it, and goint must say so.
func TestNamesAndRuns(t *testing.T) {
	for _, run := range []string{"up.then(all { y >= 0, up })", "up.expect(y >= 0)", "2.reps(i => all { y >= 0, up })", "all { up.then(up), y >= 0 }", "ran(y)", "up.then(ran(y))", "all { twice, y >= 0 }"} {
		for _, name := range nameForms {
			for _, use := range []string{"{ run r = %s  true }", "{ run r(n) = %s  true }", "dropAny(%s)", "enabled(%s)", "%s", "next(enabled(%s))", "next({ run r = %s  true })", "Set(0, 1).exists(i => next({ val m = y + i  run r = up.then(all { m >= 0, up })  %s }))"} {
				is := fmt.Sprintf(name, strings.Replace(use, "%s", run, 1), "x + 0")
				text := formsModule + "  temporal p = always((" + is + ").orKeep(x))\n}"
				p, main, err := specgen.Load(map[string]string{"main.qnt": text})
				var program *core.Program
				if err == nil {
					program, err = compile.Temporal(p, main, []string{"init", "up"}, nil, []string{"p"})
				}
				if err == nil {
					_, err = check.Run(t.Context(), program, check.Options{Temporal: []int{2}, Workers: 1})
				}
				if unused := strings.Contains(use, "true") || strings.HasPrefix(use, "dropAny"); err != nil && strings.Contains(err.Error(), "bug of goint") || err == nil && !unused {
					t.Errorf("%s: %v", is, err)
				}
			}
		}
	}
}

// tryForms checks that all of these are true, but for each second one.
func tryForms(t *testing.T, property string, texts []string) {
	tryAll(t, property, texts, func(i int) bool { return i%2 == 1 })
}

// tryAll checks which properties are false.
func tryAll(t *testing.T, property string, texts []string, isFalse func(i int) bool) {
	text := strings.Builder{}
	text.WriteString(formsModule)
	var names []string
	var ask []int
	for i, is := range texts {
		names, ask = append(names, fmt.Sprintf("p%d", i)), append(ask, 2+i)
		fmt.Fprintf(&text, "  temporal p%d = "+property+"\n", i, is)
	}
	p, main, err := specgen.Load(map[string]string{"main.qnt": text.String() + "}"})
	if err != nil {
		t.Error(err)
		return
	}
	program, err := compile.Temporal(p, main, []string{"init", "up"}, nil, names)
	if err != nil {
		t.Errorf("%s ...: %v", texts[0], err)
		return
	}
	r, err := check.Run(t.Context(), program, check.Options{Temporal: ask, Workers: 1})
	if err != nil {
		t.Error(err)
		return
	}
	for i, is := range texts {
		if a, want := r.Temporal[ask[i]], isFalse(i); a.Mistake != nil {
			t.Errorf("%s: %v", is, a.Mistake)
		} else if (a.Violated != nil) != want {
			t.Errorf("%s: violated is %t, want %t", is, !want, want)
		}
	}
}

// TestLongChains has definitions that each use the one before several times. In a condition on a step, the work must not double with each of them, wherever a next is, and whether something uses it. (Outside of a condition, a name stands for its expression, so such a chain is written out.)
func TestLongChains(t *testing.T) {
	const length = 40
	for _, link := range []string{"if (%[1]s > 2) %[1]s else %[1]s + 1", "if (%[1]s > %[1]s) 0 else %[1]s"} {
		last := fmt.Sprintf("a%d", length)
		for _, first := range []string{"val a0 = x", "val a0 = y", "temporal a0 = x", "temporal a0 = y", "temporal a0 = next(x)"} {
			chain := strings.Builder{}
			for i := range length {
				fmt.Fprintf(&chain, "%s a%d = %s  ", strings.Fields(first)[0], i+1, fmt.Sprintf(link, fmt.Sprintf("a%d", i)))
			}
			for _, use := range []string{last + " >= 0", "next(" + last + ") >= 0", last + " >= 0 and next(" + last + ") >= 0"} {
				if strings.Contains(first, "next") && strings.Contains(use, "next") {
					// No next can be inside of another one.
					continue
				}
				for _, form := range []string{
					"{ %[1]s  %[2]s %[3]s }",
					"{ %[1]s  %[2]s val u = p  %[3]s }",
					"{ %[1]s  val u = p  %[2]s %[3]s }",
					"{ %[1]s  %[2]s temporal u = p  %[3]s }",
					"{ %[1]s  %[2]s def u(n) = p  %[3]s }",
					"{ %[1]s  %[2]s %[3]s and p }",
					"{ %[1]s  %[2]s { val u = p  u and %[3]s } }",
				} {
					body := fmt.Sprintf(form, first, chain.String(), use)
					t.Run(fmt.Sprintf(form, first, link, use), func(t *testing.T) {
						t.Parallel()
						text := formsModule + "  temporal q(y, p) = " + body + "\n"
						names := []string{"p0", "p1", "p2"}
						text += "  temporal p0 = always(q(x + 0, next(x) > x).orKeep(x))\n  temporal p1 = always(q(x + 0, true).orKeep(x))\n  temporal p2 = always(q(x + 0, x < 3).orKeep(x))\n}"
						p, main, err := specgen.Load(map[string]string{"main.qnt": text})
						if err != nil {
							t.Fatal(err)
						}
						program, err := compile.Temporal(p, main, []string{"init", "up"}, nil, names)
						if err != nil {
							t.Fatal(err)
						}
						r, err := check.Run(t.Context(), program, check.Options{Temporal: []int{2, 3, 4}, Workers: 1})
						if err != nil {
							t.Fatal(err)
						}
						for i, a := range r.Temporal {
							if a.Violated != nil || a.Mistake != nil {
								t.Errorf("%s: %+v", names[i-2], a)
							}
						}
					})
				}
			}
		}
	}
}

// TestLongCalls has definitions of a module that each call the one before twice. Something in the first one that nothing uses must not make goint write them all out.
func TestLongCalls(t *testing.T) {
	for _, first := range []string{
		"n >= 0", "{ temporal u = next(n)  n >= 0 }", "{ temporal u = next(n)  temporal v = u  n >= 0 }", "{ temporal u(m) = next(m)  n >= 0 }", "{ temporal u = always(n >= 0)  n >= 0 }",
		"{ temporal u = Set(1).forall(i => next(n) > i)  n >= 0 }", "{ temporal u = dropAny(next(n))  n >= 0 }", "{ temporal u = next(x)  n >= 0 }", "{ temporal u = after(n)  n >= 0 }",
	} {
		for _, property := range []string{"always(%s)", "always((%s).orKeep(x))"} {
			t.Run(first+" "+property, func(t *testing.T) {
				t.Parallel()
				text := formsModule + "  temporal t0(n) = " + first + "\n"
				for i := range 40 {
					text += fmt.Sprintf("  temporal t%d(n) = t%d(n) and t%d(n)\n", i+1, i, i)
				}
				p, main, err := specgen.Load(map[string]string{"main.qnt": text + "  temporal p = " + fmt.Sprintf(property, "t40(x)") + "\n}"})
				if err != nil {
					t.Fatal(err)
				}
				if _, err := compile.Temporal(p, main, []string{"init", "up"}, nil, []string{"p"}); err != nil {
					t.Error(err)
				}
			})
		}
	}
}
