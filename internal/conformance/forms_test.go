package conformance

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/lower"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/types"
)

// formsOf are ways to put something into a place of a call: directly, or through a helper. %[1]s is the qualifier of s, %[2]s the call with the thing in the place,
// %[3]s the call with the name p there, %[4]s with g(1), %[5]s is the thing, and %[6]s the qualifier of a helper.
var formsOf = map[string]string{
	"directly":                    "%[1]s s = %[2]s",
	"parameter":                   "%[6]s f(p) = %[3]s\n  %[1]s s = f(%[5]s)",
	"another name":                "%[6]s f(p) = %[3]s\n  %[6]s other = f\n  %[1]s s = other(%[5]s)",
	"parameter of a parameter":    "%[6]s f(p) = %[3]s\n  %[6]s h(p) = f(p)\n  %[1]s s = h(%[5]s)",
	"operator":                    "%[6]s f(g) = %[4]s\n  %[1]s s = f(k => %[5]s)",
	"operator of a parameter":     "%[6]s f(g) = %[4]s\n  %[6]s h(g) = f(k => g(k))\n  %[1]s s = h(k => %[5]s)",
	"operator that is an operand": "%[6]s f(p) = %[3]s\n  %[6]s ap(o, p) = o(p)\n  %[1]s s = ap(f, %[5]s)",
	"local operator":              "%[1]s s = { %[6]s f(p) = %[3]s\n f(%[5]s) }",
	"lambda":                      "%[6]s ap(o, p) = o(p)\n  %[1]s s = ap(p => %[3]s, %[5]s)",
	"block":                       "%[1]s s = { val unused = 1 %[2]s }",
	"local in the helper":         "%[6]s f(g) = { def p = g(1)\n %[3]s }\n  %[1]s s = f(k => %[5]s)",
	"beside an operator":          "%[6]s f(p, o) = %[3]s\n  %[1]s s = f(%[5]s, k => k)",
}

// TestFormsAgree puts an assignment, a temporal formula, a nondet and a read of a variable into each place of a condition in a call of each built-in operator, in each kind of
// definition. TestEffectsOfBuiltIns and TestChoices compare the verdict for the direct form with Quint and the manual. Here, it must be the same for each other form. If it is
// right, the evaluator must also take the definition, or say that it does not have the operator. A temporal definition is a property as well, and that must have the same answer in each form.
func TestFormsAgree(t *testing.T) {
	calls, err := builtInCalls("types.txt", t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	// The manual does not have these two. Quint uses them in the specs that it writes itself.
	delete(calls, "test")
	delete(calls, "testOnce")
	const module = `module main {
  type T = A(bool) | B
  var x: int
  var y: int
  var z: int
  action init = all { x' = 0, y' = 0, z' = 0 }
  action step = all { x' = 1 - x, y' = y + x, z' = z, y < 2 }
  action coin = { nondet c = Set(1, 2).oneOf() c > 1 }
  %s
}
`
	// verdict returns the mistakes, and false if the text has another kind of mistake.
	verdict := func(t *testing.T, text string) (mistakes string, ok bool) {
		p, m, err := specgen.Load(map[string]string{"main.qnt": text})
		if err != nil {
			return "", false
		}
		info, err := types.Check(p)
		if err != nil {
			return "", false
		}
		if err := lower.Check(p, info); err != nil {
			return err.Error(), true
		}
		if strings.Contains(text, "temporal s = ") {
			// This is no test. See answer.
			return "", true
		}
		program, err := compile.ForTests(p, m, []string{"s"})
		if err != nil {
			return err.Error(), true
		}
		defer func() {
			if r := recover(); r != nil {
				t.Errorf("panic: %v\n%s", r, text)
			}
		}()
		if _, err := exec.New(program, exec.Options{Runs: true, Tests: true}); err != nil && !strings.Contains(err.Error(), "not supported") {
			return "exec: " + err.Error(), true
		}
		return "", true
	}
	// answer is what goint says about s as a property, or refused.
	answer := func(t *testing.T, text string) string {
		p, m, err := specgen.Load(map[string]string{"main.qnt": text})
		if err != nil {
			t.Fatal(err)
		}
		defer func() {
			if r := recover(); r != nil {
				t.Errorf("panic: %v\n%s", r, text)
			}
		}()
		got, err := decide(t.Context(), p, m, "step", "s")
		// A refusal has a code. Anything else is a bug of goint.
		if err != nil && (got != "" || !strings.Contains(err.Error(), "[QNT")) {
			t.Errorf("%s: %v\n%s", got, err, text)
		}
		return cmp.Or(got, "refused")
	}
	var compared, wrong, properties, decided atomic.Int64
	// These need variables as their second argument.
	watching := []string{"orKeep", "mustChange", "weakFair", "strongFair"}
	t.Run("operators", func(t *testing.T) {
		for name := range calls {
			t.Run(name, func(t *testing.T) {
				t.Parallel()
				write := func(at int, use string) (text string, places int) {
					text = calls[name](func(s string) string {
						if places++; places-1 == at {
							return use
						}
						if places == 2 && slices.Contains(watching, name) {
							return "(x, y)"
						}
						return s
					})
					return text, places
				}
				_, n := write(-1, "")
				helper := "def"
				switch name {
				case "assign", "assign_to", "oneOf", "apalache_generate":
					helper = "action"
				case "always", "eventually", "next", "orKeep", "mustChange", "enabled", "enabled_assign", "weakFair", "strongFair", "leadsTo":
					helper = "temporal"
				}
				for i := range n {
					for _, thing := range []string{"x' = 1", "always(x > 0)", "coin", "x > 0", "next(x) > x", "(y, x)"} {
						if thing == "(y, x)" && !(i == 1 && slices.Contains(watching, name)) {
							continue
						}
						for _, qualifier := range []string{"action", "val", "run", "temporal", "pure val"} {
							in := func(form string) string {
								direct, _ := write(i, thing)
								p, _ := write(i, "p")
								g, _ := write(i, "g(1)")
								return fmt.Sprintf(module, fmt.Sprintf(formsOf[form]+"%.0[1]s%.0[2]s%.0[3]s%.0[4]s%.0[5]s%.0[6]s", qualifier, direct, p, g, thing, helper))
							}
							want, ok := verdict(t, in("directly"))
							if !ok || strings.Contains(want, "nondet n is temporal") || strings.Contains(want, "and not nondet n") || strings.Contains(want, "nondet n needs a set of values without") {
								// In a helper, the nondet only passes on what the parameter is, and that is no mistake of the helper.
								continue
							}
							wanted := ""
							if qualifier == "temporal" && want == "" {
								wanted = answer(t, in("directly"))
							}
							if strings.Contains(want, "this has no value in a state") {
								t.Errorf("%s, place %d: the message does not say what is wrong: %s\n%s", name, i, want, in("directly"))
							}
							for _, form := range slices.Sorted(maps.Keys(formsOf)) {
								got, ok := verdict(t, in(form))
								if !ok {
									continue
								}
								if compared.Add(1); want != "" {
									wrong.Add(1)
								}
								if wanted != "" && got == "" {
									if properties.Add(1); wanted != "refused" {
										decided.Add(1)
									}
									if a := answer(t, in(form)); a != wanted {
										t.Errorf("%s, place %d, %s: the property is %s, and %s directly\n%s", name, i, form, a, wanted, in(form))
									}
								}
								if (got == "") != (want == "") {
									t.Errorf("%s, place %d, %s: %q, and %q directly\n%s", name, i, form, got, want, in(form))
								}
							}
						}
					}
				}
			})
		}
	})
	if compared.Load() < 40000 || wrong.Load() < 30000 || compared.Load()-wrong.Load() < 5000 {
		t.Errorf("only %d specs, and %d wrong ones", compared.Load(), wrong.Load())
	}
	if properties.Load() < 5000 || decided.Load() < 200 {
		t.Errorf("only %d properties, and %d with an answer", properties.Load(), decided.Load())
	}
}
