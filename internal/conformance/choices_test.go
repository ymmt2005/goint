package conformance

import (
	"fmt"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/lower"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/sim"
	"github.com/ymmt2005/goint/internal/types"
)

// choicePlaces are the arguments of built-in operators that can be an action with a nondet. The numbers count the conditions in the call that
// builtInCalls writes. By the manual of Quint, these are the operators for actions and runs.
var choicePlaces = map[string][]int{
	"all": {0, 1}, "any": {0, 1}, "ite": {1, 2}, "matchVariant": {1, 2}, "match_uses": {1}, "match_other": {1, 2},
	"then": {0, 1}, "reps": {1}, "expect": {0}, "fail": {0},
}

// runPlaces are more such arguments, but only in a run, since the result is temporal.
var runPlaces = map[string]int{"orKeep": 0}

// droppedChoices are the arguments that are actions, although the result is a value that does not depend on what they choose.
var droppedChoices = map[string]int{"enabled": 0}

// TestChoices puts a nondet into each argument of each built-in operator, in each kind of definition. goint must refuse it, unless the argument is an
// action there. A value that changes with each use would make "no violation" wrong.
func TestChoices(t *testing.T) {
	calls, err := builtInCalls("types.txt", t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	const module = `module lib { const N: bool val n = N }
module main {
  type T = A(bool) | B
  var x: int
  var y: int
  var z: int
  var b: bool
  action init = all { x' = 0, y' = 0, z' = 0, b' = true }
  action coin = { nondet c = Set(1, 2).oneOf() c > 1 }
  %s
}
`
	forms := []struct {
		name, text string
		// action says that the definition can have an action.
		action bool
	}{
		// These do not use the value. That makes no difference.
		{"unused argument", "def second(a, b) = b\n  action s = second(Set(%s), true)", false},
		{"unused argument of a parameter", "def give(f, a) = f(a)\n  action s = give(a => true, Set(%s))", false},
		{"unused operator", "def second(f, b) = b\n  action s = second(k => Set(k, %s), true)", false},
		{"unused local val", "action s = { val p = %s\n true }", false},
		{"unused local def", "action s = { def p(k) = Set(k, %s)\n true }", false},
		{"constant", "import lib(N = (Set(%s) == Set())).*\n  action s = n", false},

		// The first element is enough for true.
		{"later element", "action s = Set(1, 2).exists(k => k == 1 or Set(%s) == Set())", false},

		{"pure val", "pure val s = %s", false}, {"val", "val s = %s", false},
		{"pure def", "pure def s = %s", false}, {"def", "def s = %s", false},
		{"invariant", "invariant s = %s", false}, {"observation", "observation s = %s", false},
		{"local val", "action s = { val p = %s\n p }", false}, {"local def", "run s = { def p = %s\n p }", false},
		{"action", "action s = %s", true}, {"run", "run s = %s", true}, {"local action", "action s = { action p = %s\n p }", true},
	}
	refused := 0
	places := map[string]int{}
	// The manual does not have these two. Quint uses them in the specs that it writes itself.
	delete(calls, "test")
	delete(calls, "testOnce")
	for _, name := range slices.Sorted(maps.Keys(calls)) {
		write := func(at int, use string) (text string, places int) {
			text = calls[name](func(s string) string {
				places++
				if places-1 == at {
					return use
				}
				return s
			})
			return text, places
		}
		plain, n := write(-1, "")
		for i := range n {
			legal, dropped := slices.Contains(choicePlaces[name], i), false
			run, hasRun := runPlaces[name]
			hasRun = hasRun && run == i
			if d, ok := droppedChoices[name]; ok {
				dropped = d == i
			}
			check := func(form, without, with string, want bool) {
				if !isCorrect(t, fmt.Sprintf(module, without)) {
					// The operator is not possible there at all.
					return
				}
				places[name]++
				text := fmt.Sprintf(module, with)
				errs := checkEffects(t, text)
				if got := len(errs) == 0; got != want {
					t.Errorf("%s, place %d, %s: accepted: %v, want %v\n%s\n%v", name, i, form, got, want, text, errs)
				}
				if want {
					return
				}
				refused++
				if !strings.Contains(errs.Error(), "nondet") {
					t.Errorf("%s, place %d, %s: the message does not say that it is about nondet: %v", name, i, form, errs)
				}
			}
			direct, _ := write(i, "coin")
			passed, _ := write(i, "p")
			for _, f := range forms {
				without, with := fmt.Sprintf(f.text, plain), fmt.Sprintf(f.text, direct)
				want := dropped || legal && f.action || hasRun && f.name == "run"
				check(f.name, without, with, want)
			}
			// The operator gets the choice from a parameter.
			f := "def f(p) = " + passed + "\n  action s = "
			check("parameter", f+"f(true)", f+"f(coin)", dropped || legal)
			f = "def f(p) = " + passed + "\n  def other = f\n  action s = "
			check("other name", f+"other(true)", f+"other(coin)", dropped || legal)
			// The same, with a local definition.
			f = "def f(g) = { def p = g(1)\n " + passed + " }\n  action s = "
			check("operator", f+"f(k => true)", f+"f(k => coin)", dropped || legal)
		}
	}
	for name := range calls {
		if places[name] == 0 {
			t.Errorf("no spec with %s is correct without the nondet, so this checks nothing", name)
		}
	}
	if refused < 1000 {
		t.Errorf("only %d specs are refused", refused)
	}
}

// specs writes random steps. Each part is an action, which can choose, or a value.
type specs struct {
	*rand.Rand
	names int
	// values counts the places for a value that is no larger expression. The one with the number wrong gets a choice.
	values, wrong int
}

func (s *specs) name() string { s.names++; return fmt.Sprintf("v%d", s.names) }

// either writes a value or an action.
func (s *specs) either(depth int) string {
	if s.IntN(2) == 0 {
		return s.value(depth)
	}
	return s.action(depth)
}

func (s *specs) value(depth int) string {
	if depth == 0 || s.IntN(5) == 0 {
		if s.values++; s.values-1 == s.wrong {
			return []string{"not(coin)", "not(otherCoin)", "(coin and true)", "Set(coin).contains(true)", "{ val w = coin\n w }"}[s.IntN(5)]
		}
		return []string{"true", "(x < 1)", "not(b)"}[s.IntN(3)]
	}
	depth--
	n := s.name()
	switch s.IntN(14) {
	case 0:
		return "not(" + s.value(depth) + ")"
	case 1:
		return "(" + s.value(depth) + " or " + s.value(depth) + ")"
	case 2:
		return "(if (" + s.value(depth) + ") " + s.value(depth) + " else " + s.value(depth) + ")"
	case 3:
		return "{ val " + n + " = " + s.value(depth) + "\n " + n + " == " + s.value(depth) + " }"
	case 4:
		return "{ def " + n + "(k) = k and " + s.value(depth) + "\n " + n + "(" + s.value(depth) + ") }"
	case 5:
		return "Set(" + s.value(depth) + ").exists(" + n + " => " + n + " or " + s.value(depth) + ")"
	case 6:
		return "(match A(" + s.value(depth) + ") { | A(" + n + ") => " + n + " | B => " + s.value(depth) + " })"
	// What is not used can be an action, but not a wrong one.
	case 7:
		return "{ action " + n + " = " + s.either(depth) + "\n " + s.value(depth) + " }"
	case 8:
		return "{ def " + n + "(k) = k and " + s.value(depth) + "\n " + s.value(depth) + " }"
	case 9:
		return "ignore(" + s.either(depth) + ")"
	case 10:
		return "second(" + s.either(depth) + ", " + s.value(depth) + ")"
	case 11:
		return "give(" + n + " => " + s.value(depth) + ", " + s.either(depth) + ")"
	case 12:
		return "drop(" + n + " => " + n + " and " + s.value(depth) + ", " + s.value(depth) + ")"
	}
	return "otherSecond(" + s.value(depth) + ", " + s.value(depth) + ")"
}

func (s *specs) action(depth int) string {
	if depth == 0 || s.IntN(6) == 0 {
		return []string{"coin", "otherCoin"}[s.IntN(2)]
	}
	depth--
	n := s.name()
	switch s.IntN(11) {
	case 0:
		return "all { " + s.either(depth) + ", " + s.either(depth) + " }"
	case 1:
		return "any { " + s.either(depth) + ", " + s.either(depth) + " }"
	case 2:
		return "(if (" + s.value(depth) + ") " + s.either(depth) + " else " + s.either(depth) + ")"
	case 3:
		return "{ nondet " + n + " = Set(true, " + s.value(depth) + ").oneOf()\n all { " + n + ", " + s.either(depth) + " } }"
	case 4:
		return "{ action " + n + " = " + s.action(depth) + "\n " + n + " }"
	case 5:
		return "(match A(" + s.value(depth) + ") { | A(" + n + ") => " + s.either(depth) + " | B => " + s.either(depth) + " })"
	case 6:
		return "pass(" + s.action(depth) + ")"
	case 7:
		return "both(" + s.action(depth) + ", " + s.either(depth) + ")"
	case 8:
		return "give(" + n + " => " + s.action(depth) + ", " + s.either(depth) + ")"
	case 9:
		return "give(pass, " + s.action(depth) + ")"
	}
	return "otherSecond(" + s.either(depth) + ", " + s.action(depth) + ")"
}

// TestRandomChoices compares the checker of effects and the evaluator on random steps. If each nondet is in an action, both accept it, also
// where nothing uses the action. If one is in a value, the checker refuses it.
func TestRandomChoices(t *testing.T) {
	const module = `module main {
  type T = A(bool) | B
  var x: int
  var b: bool
  action init = all { x' = 0, b' = true }
  action coin = { nondet c = Set(1, 2).oneOf() c > 1 }
  action otherCoin = coin
  def ignore(p) = true
  def second(p, q) = q
  def otherSecond = second
  def pass(p) = p
  action both(p, q) = all { pass(p), q }
  def give(f, p) = f(p)
  def drop(f, p) = p
  action s = all { x' = x, b' = b, %s }
}
`
	wrong := 0
	for seed := range uint64(1500) {
		write := func(at int) (string, int) {
			s := &specs{Rand: rand.New(rand.NewPCG(seed, 0)), wrong: at}
			return fmt.Sprintf(module, s.either(4)), s.values
		}
		text, values := write(-1)
		if errs := checkEffects(t, text); len(errs) > 0 {
			t.Errorf("refused: %v\n%s", errs, text)
			continue
		}
		for mode, err := range evaluates(t, text) {
			if err != nil {
				t.Errorf("goint %s refuses what the checker accepts: %v\n%s", mode, err, text)
			}
		}
		if values == 0 {
			continue
		}
		wrong++
		text, _ = write(int(seed) % values)
		if errs := checkEffects(t, text); len(errs) == 0 || !strings.Contains(errs.Error(), "nondet") {
			t.Errorf("a nondet in a value: %v\n%s", errs, text)
		}
		if t.Failed() {
			return
		}
	}
	if wrong < 1000 {
		t.Errorf("only %d specs have a value", wrong)
	}
}

// isCorrect reports whether a spec has no mistakes in its types and effects. An invariant with a list has one, for example.
func isCorrect(t *testing.T, text string) bool {
	t.Helper()
	p := loadText(t, text)
	info, err := types.Check(p)
	return err == nil && lower.Check(p, info) == nil
}

// loadText reads a spec from memory, since the tests have thousands of them.
func loadText(t *testing.T, text string) *resolve.Program {
	t.Helper()
	p, err := resolve.LoadWith("a.qnt", func(string) ([]byte, error) { return []byte(text), nil })
	if err != nil {
		t.Fatal(err)
	}
	return p
}

// evaluates returns the mistake that goint verify and goint test find in the step s.
func evaluates(t *testing.T, text string) map[string]error {
	t.Helper()
	p := loadText(t, text)
	m, err := p.Main("main")
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, m, []string{"init", "s"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	_, verify := check.Run(t.Context(), program, check.Options{MaxSteps: 1})
	_, run := sim.Simulate(t.Context(), program, sim.Simulation{MaxSteps: 1, Options: sim.Options{Samples: 5}})
	return map[string]error{"verify": verify, "run": run}
}
