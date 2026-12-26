package conformance

import (
	"encoding/json"
	"errors"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/effects"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// effectDeviations are the specs of effects.txt that goint and Quint do not judge in the same way, and why. The value says what
// goint does.
var effectDeviations = map[string]struct {
	accepts bool
	reason  string
}{
	"pick":                                {true, "it is correct. Quint cannot compare the union of a and b with that of c and d"},
	"guarded":                             {true, "it is correct. Quint gives both variables to the parameter of the first branch"},
	"guarded_swapped":                     {true, "the same as guarded"},
	"option_none":                         {true, "it is correct. Quint gives a value the wrong effect if its type has an operator"},
	"set_param":                           {true, "the same as option_none. No spec can call h, since a set of operators is refused"},
	"chain_of_calls":                      {true, "it is correct. The first parameter is an operator for actions, which Quint takes for one with a fixed effect"},
	"unused_inner_binds_parameter":        {true, "f does what a does. Quint gives a the update of x, because of the action k that nothing uses"},
	"parameter_applied_to_its_result":     {true, "f does what g does. Quint gives the result of g the updates of its argument"},
	"operators_for_operator":              {true, "the same as chain_of_calls"},
	"built_in_for_operator":               {true, "the same as chain_of_calls"},
	"typed_operators_for_operator":        {true, "the same as chain_of_calls"},
	"operators_for_operator_inside_wrong": {false, "the same as parameter_in_both_branches"},
	"option_some_reads_inside":            {false, "ini names x, and is a pure def. Quint takes the operator in a value for one without effects"},
	"override_assigns_parameter":          {false, "a pure operator cannot assign. Quint does not look at what the parameters are used for"},
	"override_next_of_parameter":          {false, "the same as override_assigns_parameter"},
	"branch_assigns_parameter":            {false, "a def cannot assign. Quint does not see it because of the other branch, which has unknown updates"},
	"parameter_in_both_branches":          {false, "only one branch updates y. Quint takes it for solved that a is the same as a and y together"},
	"twice_in_unused_inner":               {false, "it updates x twice, though nothing uses this. Quint refuses the same without the parameter"},
	"twice_in_unused_argument":            {false, "the same as twice_in_unused_inner"},
	"twice_in_enabled":                    {false, "the same as twice_in_unused_inner, though this one is used"},
	"oneof_after_nondet":                  {false, "Quint takes the oneOf for that of the nondet before it. With the TypeScript backend, it stops there"},
}

// otherCodes are the specs that both refuse, but not with the same code.
var otherCodes = map[string]string{
	"option_none_reads":          "v reads x, so it is no pure def. Quint stops at ini(x, None), as in option_none",
	"chain_of_calls_wrong":       "it updates y twice. Quint stops at the definition of second, as in chain_of_calls",
	"operator_through_two_twice": "app gets two actions with different updates. Quint gives them one effect, and goint finds that x is updated twice",
}

// otherCalls are the specs of EffectCalls in which Quint finds more mistakes, and why.
var otherCalls = map[string]string{
	"then":      "Quint says for every then and reps that it reads the state, so a pure def cannot have one",
	"reps":      "the same as then",
	"reps_uses": "the same as then",
}

// checkEffects returns the mistakes in the effects of a spec, which has no others.
func checkEffects(t *testing.T, path, text string) syntax.Errors {
	t.Helper()
	if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
	p, err := resolve.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	info, err := types.Check(p)
	if err != nil {
		t.Fatal(err)
	}
	var errs syntax.Errors
	if err := effects.Check(p, info); err != nil && !errors.As(err, &errs) {
		t.Fatal(err)
	}
	return errs
}

func recordedEffects(t *testing.T) Effects {
	t.Helper()
	b, err := os.ReadFile("testdata/effects.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var out Effects
	if err := json.Unmarshal(b, &out); err != nil {
		t.Fatal(err)
	}
	return out
}

// TestEffects compares the mistakes in the specs here with those that Quint finds.
func TestEffects(t *testing.T) {
	want := recordedEffects(t)
	specs, err := Specs("effects.txt")
	if err != nil {
		t.Fatal(err)
	}
	if len(specs) != len(want.Specs) {
		t.Errorf("%d specs are recorded, and there are %d", len(want.Specs), len(specs))
	}
	for _, s := range specs {
		t.Run(s.Name, func(t *testing.T) {
			want, ok := want.Specs[s.Name]
			if !ok {
				t.Fatal("not recorded")
			}
			errs := checkEffects(t, filepath.Join(t.TempDir(), "a.qnt"), s.Text)
			if d, ok := effectDeviations[s.Name]; ok {
				if (len(errs) == 0) != d.accepts {
					t.Errorf("goint says: %v, although %s", errs, d.reason)
				}
				if (len(want) == 0) == d.accepts {
					t.Error("Quint agrees now, so this is no deviation any more")
				}
				return
			}
			got := FaultsOf(errs)
			if g, w := FaultText(s.Text, got), FaultText(s.Text, want); (g == w) == (otherCodes[s.Name] != "") || (g == "") != (w == "") {
				t.Errorf("Quint: %s. goint: %s, %v. What is known: %q", w, g, errs, otherCodes[s.Name])
			}
		})
	}
	for _, name := range slices.Concat(slices.Collect(maps.Keys(effectDeviations)), slices.Collect(maps.Keys(otherCodes))) {
		if !slices.ContainsFunc(specs, func(s Spec) bool { return s.Name == name }) {
			t.Errorf("there is no spec %s", name)
		}
	}
}

// TestEffectsOfBuiltIns compares what the built-in operators make of the effects of their arguments.
func TestEffectsOfBuiltIns(t *testing.T) {
	want := recordedEffects(t)
	calls, err := EffectCalls("types.txt", t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	if len(calls) != len(want.Calls) {
		t.Errorf("%d calls are recorded, and there are %d", len(want.Calls), len(calls))
	}
	path := filepath.Join(t.TempDir(), "a.qnt")
	for name, text := range calls {
		errs := checkEffects(t, path, text)
		w, ok := want.Calls[name]
		if g := FaultText(text, FaultsOf(errs)); (g == w) == (otherCalls[name] != "") || !ok {
			t.Errorf("%s: Quint: %s. goint: %s, %v\n%s", name, w, g, errs, text)
		}
	}
}
