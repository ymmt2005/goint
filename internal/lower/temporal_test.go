package lower_test

import (
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/specgen"
)

const temporalModule = `module limited {
  const K: int
  assume small = K < 3
  val limit = Set(K)
  temporal soon(e) = eventually(e == K)
  temporal never = always(false)
}
module main {
  import limited(K = 5) as odd
  var x: int
  var y: int
  val vars = (x, y)
  val sum = x + y
  action init = all { x' = 0, y' = 0 }
  action onlyX = x' = 1
  action coin = { nondet i = Set(1, 2).oneOf()  i > 1 }
  action step = any { all { x' = y, y' = x }, { nondet i = Set(1, 2).oneOf()  all { x' = i, y' = i } } }
  pure val N = 3
  temporal ifPossible = if (enabled(onlyX)) onlyX else x' = 2
  temporal t = onlyX
  temporal go(n) = x' = n
  temporal can1(a) = enabled(a)
  temporal can2(c) = enabled(if (c) x' = 1 else x' = 2)
  temporal can = enabled(onlyX)
  temporal second(p, q) = q
  temporal soon(p) = eventually(p)
  temporal keeps(a, e) = always(a.orKeep(e))
  temporal limited(a, e) = a.orKeep(e)
  temporal fairForY(a) = weakFair(a, y)
  temporal wrong(v) = v > 0 and limited(v > 0, x)
`

// compileTemporal returns the condition of a property, or the mistake.
func compileTemporal(t *testing.T, definitions string) (*core.Func, error) {
	t.Helper()
	p, m, err := specgen.Load(map[string]string{"main.qnt": temporalModule + definitions + "\n}"})
	if err != nil {
		t.Fatalf("%s: %v", definitions, err)
	}
	program, err := compile.Temporal(p, m, []string{"init", "step"}, nil, []string{"property"})
	if err != nil {
		return nil, err
	}
	return program.Conditions[2], nil
}

// TestRefusedProperties has a property for each reason to refuse one. The specs of package conformance have what goint accepts.
func TestRefusedProperties(t *testing.T) {
	for property, want := range map[string]string{
		"x > 0":                                 "no temporal operator",
		"enabled(step)":                         "no temporal operator",
		"step":                                  "this value depends on a nondet",
		"onlyX":                                 "can only read the state, but this updates x",
		"always(step)":                          "this updates x, y, which is not possible in an argument of always",
		"coin":                                  "this value depends on a nondet",
		"always(coin)":                          "this is an action, which has no value here",
		"always(next(x) > 0)":                   "next is only possible inside orKeep or mustChange",
		"always(next(x == 1))":                  "next is only possible inside orKeep or mustChange, as in",
		"always((next(next(x)) > 0).orKeep(x))": "not possible in an argument of next",
		"always((enabled(x' = next(x))).orKeep(x))":                               "enabled needs an action without enabled",
		"always((enabled(all { enabled(onlyX), x' = 1 })).orKeep(x))":             "enabled needs an action",
		"always(({ val v = x  enabled(all { x < 3, v' = 1 }) }).orKeep(x))":       "the left side of an assignment must be a variable",
		"always(({ val v = x  next(enabled(all { x < 3, v' = 1 })) }).orKeep(x))": "the left side of an assignment must be a variable",
		"always(next(x) > 0 implies x > 0)":                                       "next is only possible inside orKeep or mustChange",
		"always(always(x > 0).orKeep(x))":                                         "always is a temporal formula, which has no value here",
		"always((x > 0).orKeep(x) and x > 0)":                                     "only possible directly below always",
		"eventually((x > 0).orKeep(x))":                                           "only possible directly below always",
		"always((x > 0).mustChange(x))":                                           "only possible directly below eventually",
		"soon(limited(step, vars))":                                               "only possible directly below always",
		"(x > 0).mustChange(x) leadsTo x > 0":                                     "only possible directly below eventually",
		"soon(wrong(x))":                                                          "A condition around it can go into A, at main.qnt:28:28",
		"fairForY(onlyX)":                                                         "this action must say what the next value of y is, since weakFair asks whether it can change, at main.qnt:29:35",
		"always((x > 0).orKeep(sum))":                                             "must be a variable or a tuple of variables",
		"always((x > 0).orKeep(Set(x, y)))":                                       "A set does not change if two variables exchange",
		"always((x > 0).orKeep((x, 1)))":                                          "must be a variable or a tuple of variables",
		"weakFair(step, (x, x + 1))":                                              "must be a variable or a tuple of variables",
		"Set(1).forall(i => weakFair(step, i))":                                   "must be a variable or a tuple of variables",
		"weakFair(onlyX, vars)":                                                   "must say what the next value of y is",
		"strongFair(x > 0, vars)":                                                 "must say what the next value of x is",
		"weakFair(always(x > 0), vars)":                                           "weakFair needs an action without enabled",
		"Set(x, 1).forall(i => eventually(x == i))":                               "must be the same in all states, but this reads",
		"always(x > 0) == always(y > 0)":                                          "an argument of == cannot be a temporal formula",
		// Something temporal that nothing uses does not count.
		"{ temporal unused = always(x > 0)  x > 0 }":        "no temporal operator",
		"second(always(x > 0), x > 0)":                      "no temporal operator",
		"x > 0 or second(eventually(x > 0), enabled(step))": "no temporal operator",
		// The order must not matter, and neither must a definition in between.
		"always(enabled(ifPossible))":                                  "enabled needs an action",
		"always(enabled(onlyX)) and always(enabled(ifPossible))":       "enabled needs an action",
		"always(ifPossible.orKeep(x)) and always(enabled(ifPossible))": "enabled needs an action",
		"always(can) and weakFair(all { can, onlyX }, x)":              "weakFair needs an action",
		"weakFair(all { enabled(onlyX), onlyX }, x)":                   "weakFair needs an action",
		"weakFair(ifPossible, x) and always(can)":                      "weakFair needs an action",
		"weakFair(t, x)":                                                      "weakFair needs an action without enabled",
		"strongFair(go(1), x)":                                                "strongFair needs an action",
		"always(enabled(t))":                                                  "enabled needs an action without enabled",
		"always(can1(t))":                                                     "enabled needs an action",
		"always(can1(ifPossible))":                                            "enabled needs an action",
		"always(can1(can1(onlyX)))":                                           "enabled needs an action",
		"always(can2(enabled(onlyX)))":                                        "enabled needs an action",
		"always({ temporal c = enabled(onlyX)  can2(c) })":                    "enabled needs an action",
		"always({ temporal a = onlyX  can1(a) })":                             "enabled needs an action",
		"always({ temporal a(n) = x' = n  enabled(a(1)) })":                   "enabled needs an action",
		"always(Set(enabled(onlyX)).forall(c => can2(c)))":                    "enabled needs an action",
		"always((can2(enabled(onlyX))).orKeep(x))":                            "enabled needs an action",
		"weakFair(step, N)":                                                   "must be a variable or a tuple of variables",
		"x >= 0 or { nondet i = Set(1).oneOf()  always(x > i) }":              "after nondet i, there must be an action",
		"{ nondet i = Set(1).oneOf()  always(x > i) }":                        "In a temporal formula, use exists or forall",
		"Set(always(x > 0)).forall(p => always(p))":                           "the set of forall cannot be a temporal formula",
		"always(match Some(1) { | Some(i) => always(x > i) | None => true })": "is temporal and depends on x, which is not possible in an argument of match",
	} {
		_, err := compileTemporal(t, "  type Option = Some(int) | None\n  temporal property = "+property)
		switch {
		case err == nil:
			t.Errorf("%s: goint accepts it", property)
		case !strings.Contains(err.Error(), want):
			t.Errorf("%s: %v, want %s", property, err, want)
		}
	}
}

// TestPartsOfProperty checks that a part without a temporal operator is one function, however often the property uses it, and that it calls the definitions of the spec instead of writing them out.
func TestPartsOfProperty(t *testing.T) {
	f, err := compileTemporal(t, `  pure def slow(n) = 1.to(n).fold(0, (a, i) => a + i)
  val state = slow(x)
  temporal both(p) = always(p) and eventually(p)
  temporal property = both(state > slow(3)) and weakFair(step, vars)`)
	if err != nil {
		t.Fatal(err)
	}
	conditions, calls := map[*core.Func]bool{}, 0
	core.Walk(f.Formula, func(f core.Formula) {
		if h, ok := f.(*core.Holds); ok {
			conditions[h.Cond] = true
			for _, a := range h.Cond.Value.(*core.Op).Args {
				if _, ok := a.(*core.Call); ok {
					calls++
				}
			}
		}
		if f, ok := f.(*core.Fair); ok {
			if _, ok := f.Action.Action.(*core.Do); !ok || len(f.Vars) != 2 {
				t.Errorf("the action is written out: %T", f.Action.Action)
			}
		}
	})
	if len(conditions) != 1 || calls != 4 {
		t.Errorf("%d conditions, and %d calls", len(conditions), calls)
	}
}

// TestAssumptionsOfProperty checks that goint looks at what an instance assumes, if only a property uses it.
func TestAssumptionsOfProperty(t *testing.T) {
	for property, want := range map[string]int{
		"always(x < 3)":                           0,
		"odd::limit.forall(i => always(x < i))":   1,
		"always(odd::limit.contains(x))":          1,
		"weakFair(step, vars) and odd::soon(x)":   1,
		"weakFair(step, vars) implies odd::never": 1,
	} {
		p, m, err := specgen.Load(map[string]string{"main.qnt": temporalModule + "  temporal property = " + property + "\n}"})
		if err != nil {
			t.Fatal(err)
		}
		program, err := compile.Temporal(p, m, []string{"init", "step"}, nil, []string{"property"})
		if err != nil {
			t.Errorf("%s: %v", property, err)
		} else if got := len(program.Assumptions); got != want {
			t.Errorf("%s: %d assumptions, want %d", property, got, want)
		}
	}
}

// TestNestedIff checks that a formula with shared parts takes no more time than it has parts.
func TestNestedIff(t *testing.T) {
	const levels = 60
	f, err := compileTemporal(t, "  temporal property = "+strings.Repeat("(eventually(x > 0) iff ", levels)+"always(y > 0)"+strings.Repeat(")", levels))
	if err != nil {
		t.Fatal(err)
	}
	seen := 0
	core.Walk(f.Formula, func(core.Formula) { seen++ })
	if seen > 10*levels {
		t.Errorf("%d parts", seen)
	}
}
