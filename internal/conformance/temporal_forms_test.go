package conformance

import (
	"fmt"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/specgen"
)

// nameForms are the ways to give the name y to an expression, which comes last.
var nameForms = []string{
	"{ val y = %[2]s  %[1]s }", "{ def y = %[2]s  %[1]s }", "{ temporal y = %[2]s  %[1]s }", "{ val z = %[2]s  val y = z  %[1]s }", "{ temporal z = %[2]s  temporal y = z  %[1]s }",
	"{ def f(n) = %[2]s  val y = f(1)  %[1]s }", "{ temporal f(y) = %[1]s  f(%[2]s) }", "call(y => %[1]s, %[2]s)",
}

// stepUses are true in each step if y stands for x + 0, and stateUses in each behavior.
var (
	stepUses  = []string{"next(y) == y + 1", "next(y) == x + 1", "next(x) == y + 1", "next(y + 1) > next(y)", "enabled(all { y == x, x < 3, up }) and next(y) != y", "{ temporal ny = next(y)  ny > y }", "{ val k = y  next(k) > k }"}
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
	droppers     = []string{"dropVal(%s)", "dropDef(%s)", "dropCall(%s)", "dropTemporal(%s)", "dropNested(%s)", "dropLambda(%s)", "dropBlock(%s)", "call(dropVal, %s)", "call(b => true, %s)", "{ temporal k = %s  true }", "{ temporal k(n) = %s  true }"}
	stepDroppers = []string{"dropPick(%s)", "Set(%s).forall(b => true)", "Set(%s).size() == 1"}
)

const formsModule = `module main {
  type Option = Some(int) | None
  var x: int
  action init = x' = 0
  action up = all { x < 3, x' = x + 1 }
  temporal call(f, p) = f(p)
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
  action pickIf(p) = { nondet i = (if (p) Set(1) else Set()).oneOf()  true }
  action pickValue(p) = { nondet i = Set(p).oneOf()  i and true }
  action pickAfter(p) = { nondet i = Set(1).oneOf()  all { i > 0, p } }
  action pickName(p) = { val s = if (p) Set(1) else Set()  nondet i = s.oneOf()  i > 0 }
  action pickNested(p) = { nondet i = Set(1).oneOf()  nondet j = (if (p) Set(i) else Set()).oneOf()  true }
  action dropPick(p) = { nondet i = Set(p).oneOf()  true }
`

// TestFormsOfNames combines each way to define a name with each use of it, and with two ways to pass on the result, also to where nothing uses it. goint decides whether names stand for expressions before it translates a property, and a place that it
// overlooks could make next(y) the same as y.
func TestFormsOfNames(t *testing.T) {
	for _, kind := range []struct {
		name, property    string
		uses, same, drops []string
	}{
		{"step", "always((%s).orKeep(x))", stepUses, append(append([]string{}, carriers...), stepCarriers...), append(append([]string{}, droppers...), stepDroppers...)},
		{"state", "always(x >= 0) and (%s)", stateUses, carriers, droppers},
	} {
		all := append(append([]string{"%s"}, kind.same...), kind.drops...)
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

// tryForms checks that all of these are true, but for each second one.
func tryForms(t *testing.T, property string, texts []string) {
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
		if a, want := r.Temporal[ask[i]], i%2 == 1; a.Mistake != nil {
			t.Errorf("%s: %v", is, a.Mistake)
		} else if (a.Violated != nil) != want {
			t.Errorf("%s: violated is %t, want %t", is, !want, want)
		}
	}
}
