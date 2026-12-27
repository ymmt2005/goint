package conformance

import (
	"context"
	"fmt"
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/sim"
	"github.com/ymmt2005/goint/internal/specgen"
)

// placeOf are ways to read x in a value. x is 5 at the place, and other numbers before and after it.
var placeOf = map[string]string{
	"variable":                    "x",
	"operator":                    "x + 0",
	"definition":                  "now",
	"definition with a parameter": "same(x)",
	"parameter that is not used":  "readsToo(0)",
	"written-out call":            "ap(k => k, x)",
	"operator that reads":         "ap(k => x, 0)",
	"name of an operator":         "ap(readsToo, 0)",
	"two layers":                  "apTwice(k => k, x)",
	"condition":                   "if (x > 3) x else 0",
	"condition only":              "if (x == 5) 5 else 0",
	"any":                         "if (any { x == 5, false }) 5 else 0",
	"all":                         "if (all { x == 5, true }) 5 else 0",
	"match":                       "match o { | A(n) => n | B => 0 }",
	"match with a use":            "match A(1) { | A(n) => x | B => 0 }",
	"block":                       "{ val a = x a }",
	"local operator":              "{ def g(k) = k + x g(0) }",
	"operator on a local":         "{ val a = x ap(k => k, a) }",
	"loop":                        "Set(x).fold(0, (a, e) => a + e)",
	"use in a loop":               "Set(1).fold(0, (a, e) => a + x)",
	"record":                      "{ f: x }.f",
	"tuple":                       "(x, 1)._1",
	"instance":                    "lib::read",
	"instance with a parameter":   "lib::add(x - 1)",
}

// laterUses are the places of a first use of v after a run has moved on. The state after inc has another x.
var laterUses = map[string]string{
	"then":                    "inc.then(is(v))",
	"assert after then":       "inc.then(all { assert(v == 5), stay })",
	"third":                   "inc.then(inc).then(is(v))",
	"expect":                  "inc.expect(v == 5)",
	"expect after then":       "inc.then(inc).expect(v == 5)",
	"reps":                    "3.reps(i => is(v))",
	"reps after then":         "inc.then(2.reps(i => is(v)))",
	"after reps":              "2.reps(i => inc).then(is(v))",
	"all":                     "all { inc.then(inc), assert(v == 5) }",
	"all after any":           "all { any { inc.then(inc) }, assert(v == 5) }",
	"all after if":            "all { if (true) inc.then(inc) else inc, assert(v == 5) }",
	"all after else":          "all { if (false) inc else inc.then(inc), assert(v == 5) }",
	"all after match":         "all { match A(1) { | A(n) => inc.then(inc) | B => inc }, assert(v == 5) }",
	"all after a definition":  "all { incTwice, assert(v == 5) }",
	"all after a call":        "all { incTimes(2), assert(v == 5) }",
	"all after an operator":   "all { run1(k => inc.then(inc)), assert(v == 5) }",
	"all after a parameter":   "all { itself(inc.then(inc)), assert(v == 5) }",
	"all after a local":       "{ action t = inc.then(inc) all { t, assert(v == 5) } }",
	"all after a local, then": "{ action t = inc.then(inc) all { t, assert(v == 5) }.then(is(v)) }",
	"all after reps":          "all { 2.reps(i => inc), assert(v == 5) }",
	"all after expect":        "all { inc.then(inc).expect(true), assert(v == 5) }",
	"all in all":              "all { all { inc.then(inc) }, assert(v == 5) }",
	"all after nondet":        "all { { nondet n = Set(1).oneOf() inc.then(inc) }, assert(v == 5) }",
	"branch of any":           "any { inc.then(is(v)) }",
	"branch of if":            "if (x == 5) inc.then(is(v)) else inc",
	"branch of match":         "match o { | A(n) => inc.then(is(v)) | B => inc }",
	"nondet":                  "{ nondet n = Set(1).oneOf() inc.then(is(v)) }",
	"argument":                "inc.then(run1(k => is(v)))",
	"local value":             "{ val w = v inc.then(is(w)) }",
	"local value of two":      "{ val w = v + 0 inc.then(is(w)) }",
	"fail":                    "inc.then(all { v != 5, stay }).fail().then(init)",
	"twice":                   "inc.then(is(v)).then(is(v))",
	"here and later":          "is(v).then(is(v))",
}

// waysToKeep are the places where the value gets the name v. %[1]s is the value, %[2]s its use.
var waysToKeep = map[string]string{
	"local":     "{ val v = %[1]s %[2]s }",
	"argument":  "withValue(%[1]s, v => %[2]s)",
	"def":       "{ pure val one = 1 val v = %[1]s %[2]s }",
	"in a call": "run1(k => { val v = %[1]s %[2]s })",
	"in an all": "all { true, { val v = %[1]s %[2]s } }",
}

// TestValueOfItsPlace checks the rule that a local value and an argument have the value of the state in which a run comes to their place, whatever uses them first. The evaluator
// must know for that where a run goes on to another state.
func TestValueOfItsPlace(t *testing.T) {
	const text = `module lib {
  var y: int
  action setAll(n) = y' = n
  def read = y
  def add(n) = n + 1 + 0 * y
}
module main {
  import lib as lib
  type T = A(int) | B
  var x: int
  var o: T
  action setAll(n) = all { x' = n, o' = A(n), lib::setAll(n) }
  action init = setAll(3)
  action inc = setAll(x + 1)
  action stay = setAll(x)
  action incTwice = inc.then(inc)
  run incTimes(n) = n.reps(i => inc)
  action is(n) = all { assert(n == 5), inc }
  action run1(g) = g(1)
  action itself(p) = p
  action withValue(n, g) = g(n)
  val now = x
  def same(n) = n
  def readsToo(n) = n + x
  def ap(g, n) = g(n)
  def apTwice(g, n) = ap(g, ap(g, n))
%s}
`
	for way, write := range waysToKeep {
		for _, wrong := range []bool{false, true} {
			t.Run(fmt.Sprint(way, " ", wrong), func(t *testing.T) {
				t.Parallel()
				var tests strings.Builder
				var names, texts []string
				for _, is := range slices.Sorted(maps.Keys(placeOf)) {
					for _, use := range slices.Sorted(maps.Keys(laterUses)) {
						v := placeOf[is]
						if wrong {
							v = "1 + " + v
							if strings.HasPrefix(placeOf[is], "if") {
								v = "1 + (" + placeOf[is] + ")"
							}
						}
						names = append(names, fmt.Sprintf("t%dTest", len(names)))
						texts = append(texts, fmt.Sprintf(write, v, laterUses[use]))
						fmt.Fprintf(&tests, "  run %s = init.then(inc).then(inc).then(%s)\n", names[len(names)-1], texts[len(texts)-1])
					}
				}
				p, m, err := specgen.Load(map[string]string{"main.qnt": fmt.Sprintf(text, tests.String())})
				if err != nil {
					t.Fatal(err)
				}
				program, err := compile.ForTests(p, m, names)
				if err != nil {
					t.Fatal(err)
				}
				for _, off := range []exec.Optimization{0, exec.All} {
					seen := 0
					err := sim.Test(context.Background(), program, sim.Options{Seed: 1, Samples: 1, Off: off}, func(r *sim.Result) {
						if seen++; r.OK == wrong {
							t.Errorf("%s: passes: %v, %v", texts[r.Test], r.OK, r.Err)
						}
					})
					if err != nil || seen != len(names) {
						t.Fatal(seen, err)
					}
				}
			})
		}
	}
}
