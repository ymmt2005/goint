package conformance

import (
	"context"
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/sim"
)

// parameterUses are expressions whose value is that of the parameter v. f is a parameter that stands for the identity.
var parameterUses = []string{
	"v", "same(v)", "block(v)", "wrapped(v)", "twice(v)", "second(0, v)", "calls(same, v)", "calls(block, v)", "calls(k => k, v)", "f(v)", "calls(f, v)",
	"[v][0]", "constant(v)", "{ val w = v w }", "{ val w = block(v) w }", "{ def g(k) = k g(v) }", "{ def g(k) = v g(0) }", "{ def g = { val a = 0 k => k } g(v) }",
	"{ def g = { val z = 0 (k) => k + z } g(v) }", "{ def g = { val a = 0 k => v } g(0) }", "{ def g = block g(v) }", "{ def g(k) = block(k) calls(g, v) }",
	"crossed(f, v)", "crossed(k => block(k), v)", "crossed({ val a = 0 f }, v)", "[0].foldl(v, (a, _) => block(a))", "[1].select(k => block(v) == k)[0]",
}

// parameterPlaces are runs that change n and then use the parameter.
var parameterPlaces = []string{
	"inc.then(all { assert(%s == 1), inc })", "inc.expect(%s == 1)", "inc.then(inc).then(all { %s == 1, inc })", "inc.then(2.reps(_ => all { assert(%s == 1), inc }))",
	"inc.then(any { all { %s == 1, inc } })", "inc.then({ nondet x = Set(%s).oneOf() all { assert(x == 1), inc } })", "inc.then({ action go = all { %s == 1, inc } go.then(go) })",
	// These also assign to the parameter.
	"(v' = v + 1).then(all { assert(%s == 1), inc })", "change(v, %s + 1).expect(%[1]s == 1)", "by(u => u' = u + 1, v).then(all { assert(%s == 1), inc })", "place(v, 5).then(place(v, 6)).expect(%s == 1 and n == 6)", "all { %s == 1, place(v, 2) }.then(all { assert(%[1]s == 1), inc })",
}

// parameterCalls pass the variable n to the run r.
var parameterCalls = []string{"r%d(n, k => k)", "outer%d(n, same)", "outerBlock%d(n, block)", "crossed%d(k => k, n)"}

// parameterSpec has a test for each way to use a parameter, in each place and with each call. The value at the time of the call is 1.
func parameterSpec(places []string) (text string, names []string) {
	var b strings.Builder
	b.WriteString(`module lib { const F: int => int def constant(k) = F(k) }
module main {
  import lib(F = { val z = 0 (k) => k + z }).*
  var n: int
  def second(a, b) = b
  def same(k) = k
  def block = { val z = 0 (k) => k + z }
  def wrapped(k) = block(k)
  def twice(k) = wrapped(wrapped(k))
  def calls(f, k) = f(k)
  // The names are those of the runs, with other meanings.
  def crossed(v, f) = v(f)
  action by(f, v) = f(v)
  action place(v, e) = v' = e
  action change = { val z = 0 (v, e) => v' = e + z }
  action init = n' = 1
  action inc = n' = n + 1
`)
	i := 0
	for _, place := range places {
		for _, use := range parameterUses {
			fmt.Fprintf(&b, "  run r%d(v, f) = %s\n  run outer%[1]d(v, f) = r%[1]d(v, f)\n  run outerBlock%[1]d = { val z = 0 (v, f) => r%[1]d(v, f) }\n  run crossed%[1]d(v, f) = r%[1]d(f, v)\n", i, fmt.Sprintf(place, use))
			for k, call := range parameterCalls {
				name := fmt.Sprintf("t%d_%dTest", i, k)
				fmt.Fprintf(&b, "  run %s = init.then(%s)\n", name, fmt.Sprintf(call, i))
				names = append(names, name)
			}
			i++
		}
	}
	return b.String() + "}\n", names
}

// TestParametersAreValues checks that a parameter has the value of the time of the call, also after the next step, however the body uses it. It is a
// variable only on the left side of an assignment. GOINT_PARAMETERS=dir writes the specs, to run them with Quint.
func TestParametersAreValues(t *testing.T) {
	t.Parallel()
	for _, wrong := range []bool{false, true} {
		for i, place := range parameterPlaces {
			if wrong {
				// The value of the next state.
				place = strings.ReplaceAll(place, "== 1", "== 2")
			}
			text, names := parameterSpec([]string{place})
			if f := os.Getenv("GOINT_PARAMETERS"); f != "" {
				if err := os.WriteFile(fmt.Sprintf("%s/p%d_%v.qnt", f, i, wrong), []byte(text), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			p := loadText(t, text)
			m, err := p.Main("main")
			if err != nil {
				t.Fatal(err)
			}
			program, err := compile.ForTests(p, m, names)
			if err != nil {
				t.Fatalf("%v\n%s", err, text)
			}
			seen := 0
			err = sim.Test(context.Background(), program, sim.Options{Seed: 1, Samples: 1}, func(r *sim.Result) {
				seen++
				if r.OK == wrong {
					t.Errorf("%s with %s, %s: passes: %v, %v", place, parameterUses[r.Test/len(parameterCalls)], names[r.Test], r.OK, errors.Unwrap(r.Err))
				}
			})
			if err != nil || seen != len(names) {
				t.Fatal(seen, err)
			}
		}
	}
}
