package conformance

import (
	"errors"
	"maps"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/lower"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// effectDeviations are the specs of effects.txt that goint and Quint do not judge in the same way, and why. The value says what
// goint does.
var effectDeviations = map[string]struct {
	accepts bool
	reason  string
}{
	"constant_that_assigns":                  {false, "the value of a constant must be pure, also for Quint, but it does not see what a built-in operator does"},
	"pick":                                   {true, "it is correct. Quint cannot compare the union of a and b with that of c and d"},
	"guarded":                                {true, "it is correct. Quint gives both variables to the parameter of the first branch"},
	"guarded_swapped":                        {true, "the same as guarded"},
	"option_none":                            {true, "it is correct. Quint gives a value the wrong effect if its type has an operator"},
	"set_param":                              {true, "the same as option_none. No spec can call h, since a set of operators is refused"},
	"chain_of_calls":                         {true, "it is correct. The first parameter is an operator for actions, which Quint takes for one with a fixed effect"},
	"unused_inner_binds_parameter":           {true, "f does what a does. Quint gives a the update of x, because of the action k that nothing uses"},
	"parameter_applied_to_its_result":        {true, "f does what g does. Quint gives the result of g the updates of its argument"},
	"operators_for_operator":                 {true, "the same as chain_of_calls"},
	"built_in_for_operator":                  {true, "the same as chain_of_calls"},
	"typed_operators_for_operator":           {true, "the same as chain_of_calls"},
	"operators_for_operator_inside_wrong":    {false, "the same as parameter_in_both_branches"},
	"option_some_reads_inside":               {false, "ini names x, and is a pure def. Quint takes the operator in a value for one without effects"},
	"override_assigns_parameter":             {false, "a pure operator cannot assign. Quint does not look at what the parameters are used for"},
	"override_next_of_parameter":             {false, "the same as override_assigns_parameter"},
	"branch_assigns_parameter":               {false, "a def cannot assign. Quint does not see it because of the other branch, which has unknown updates"},
	"parameter_in_both_branches":             {false, "only one branch updates y. Quint takes it for solved that a is the same as a and y together"},
	"twice_in_unused_inner":                  {false, "it updates x twice, though nothing uses this. Quint refuses the same without the parameter"},
	"twice_in_unused_argument":               {false, "the same as twice_in_unused_inner"},
	"twice_in_enabled":                       {false, "the same as twice_in_unused_inner, though this one is used"},
	"oneof_after_nondet":                     {false, "Quint takes the oneOf for that of the nondet before it. With the TypeScript backend, it stops there"},
	"nondet_in_val":                          {false, "only an action can choose. The manual of Quint says so, but its checker only looks at the top level of a module"},
	"nondet_in_pure":                         {false, "the same as nondet_in_val"},
	"nondet_that_differs_from_itself":        {false, "the same as nondet_in_val"},
	"nondet_in_match":                        {false, "the same as nondet_in_val"},
	"nondet_in_match_of_invariant":           {false, "the same as nondet_in_val"},
	"nondet_in_match_of_parameter":           {false, "the same as nondet_in_val"},
	"nondet_in_if_of_actions":                {false, "the same as nondet_in_val"},
	"nondet_in_and":                          {false, "the same as nondet_in_val"},
	"nondet_in_or":                           {false, "the same as nondet_in_val"},
	"nondet_in_implies":                      {false, "the same as nondet_in_val"},
	"nondet_in_equality":                     {false, "the same as nondet_in_val"},
	"nondet_in_temporal_of_action":           {false, "the same as nondet_in_val"},
	"nondet_in_def":                          {false, "the same as nondet_in_val"},
	"nondet_in_invariant":                    {false, "the same as nondet_in_val"},
	"nondet_in_local_val":                    {false, "the same as nondet_in_val"},
	"nondet_in_val_of_parameter":             {false, "the same as nondet_in_val"},
	"nondet_through_other_name":              {false, "the same as nondet_in_val"},
	"nondet_in_not":                          {false, "the same as nondet_in_val"},
	"nondet_in_if":                           {false, "the same as nondet_in_val"},
	"nondet_in_exists":                       {false, "the same as nondet_in_val"},
	"nondet_in_expect":                       {false, "the same as nondet_in_val"},
	"nondet_in_assert":                       {false, "the same as nondet_in_val"},
	"nondet_in_condition_of_run":             {false, "the same as nondet_in_val"},
	"nondet_in_not_of_run":                   {false, "the same as nondet_in_val"},
	"nondet_in_constant":                     {false, "the same as nondet_in_val"},
	"nondet_in_unused_argument":              {false, "the same as nondet_in_val. This does not depend on whether something uses the value"},
	"nondet_in_argument_of_operator":         {false, "the same as nondet_in_val, whatever the operator does with it"},
	"nondet_in_unused_name_for_operator":     {false, "the same as nondet_in_argument_of_operator"},
	"nondet_in_unused_local_operator":        {false, "the same as nondet_in_argument_of_operator"},
	"nondet_that_unused_value_makes":         {false, "the same as nondet_in_val_of_parameter"},
	"enabled":                                {false, "the manual of Quint says that enabled is in the Temporal mode, which only a temporal definition can have"},
	"enabled_in_action":                      {false, "the same as enabled"},
	"enabled_in_def_of_action":               {false, "the same as enabled"},
	"enabled_of_enabled":                     {false, "the manual of Quint says that the argument of enabled must be in the Action mode"},
	"enabled_of_enabled_argument":            {false, "the same as enabled_of_enabled"},
	"enabled_of_enabled_element":             {false, "the same as enabled_of_enabled"},
	"enabled_of_temporal_definition":         {false, "the same as enabled_of_enabled, since a temporal definition is in the Temporal mode, whatever is in it"},
	"enabled_of_temporal_operator":           {false, "the same as enabled_of_temporal_definition"},
	"enabled_of_local_temporal_definition":   {false, "the same as enabled_of_temporal_definition"},
	"enabled_of_local_temporal_operator":     {false, "the same as enabled_of_temporal_definition"},
	"enabled_of_temporal_argument":           {false, "the same as enabled_of_temporal_definition"},
	"fairness_of_temporal_definition":        {false, "the same as enabled_of_temporal_definition"},
	"strong_fairness_of_enabled":             {false, "the same as enabled_of_enabled"},
	"action_is_temporal_definition":          {false, "an action cannot be in the Temporal mode, as with enabled"},
	"all_with_temporal_definition":           {false, "the same as action_is_temporal_definition"},
	"any_with_temporal_definition":           {false, "the same as all_with_temporal_definition"},
	"run_temporal":                           {false, "only a temporal definition can be in the Temporal mode, as with enabled"},
	"nondet_in_or_keep_of_run":               {false, "the same as run_temporal"},
	"always_of_constant_in_val":              {false, "the same as enabled. Quint only sees that no variable is in it"},
	"temporal_name_for_action":               {false, "the same as action_is_temporal_definition"},
	"temporal_name_for_action_in_enabled":    {false, "the same as enabled_of_temporal_definition"},
	"val_is_temporal_definition":             {false, "the same as action_is_temporal_definition"},
	"invariant_is_temporal_definition":       {false, "the same as action_is_temporal_definition"},
	"run_expects_temporal_definition":        {false, "the same as action_is_temporal_definition"},
	"assume_temporal_definition":             {false, "the same as action_is_temporal_definition"},
	"assume_enabled":                         {false, "the same as enabled"},
	"constant_is_temporal_definition":        {false, "the same as action_is_temporal_definition"},
	"constant_is_temporal_operator":          {false, "the same as action_is_temporal_definition"},
	"nondet_from_temporal_definition":        {false, "the same as action_is_temporal_definition"},
	"nondet_before_enabled":                  {false, "the manual of Quint says that what follows a nondet is in the Action mode"},
	"nondet_before_next":                     {false, "the same as nondet_before_enabled"},
	"enabled_in_ignored_argument":            {false, "the same as enabled, whatever yes does with it"},
	"enabled_in_ignored_operator":            {false, "the same as enabled, whatever ignore does with it"},
	"fold_result_in_enabled":                 {false, "the same as enabled_of_enabled, from the second element on"},
	"enabled_in_ignored_argument_of_enabled": {false, "the same as enabled_of_enabled"},
	"enabled_as_argument_of_action":          {false, "the same as enabled"},
	"match_of_next_in_action":                {false, "an action cannot be in the Temporal mode. Quint loses what the value of a match does"},
	"match_of_next_in_enabled":               {false, "the same as match_of_next_in_action"},
	"local_temporal_definition_twice":        {false, "the same as enabled_of_temporal_definition"},
	"fold_start_in_enabled":                  {false, "the same as enabled_of_enabled"},
}

// otherCodes are the specs that both refuse, but not with the same code.
var otherCodes = map[string]string{
	"built_ins_for_operator_wrong": "f gives enabled to k, which is a mistake whatever k does. Quint stops at the use of f",
	"nondet_in_assume":             "an assumption cannot choose a value. Quint says that what follows the nondet is no Boolean, though it is",
	"option_none_reads":            "v reads x, so it is no pure def. Quint stops at ini(x, None), as in option_none",
	"chain_of_calls_wrong":         "it updates y twice. Quint stops at the definition of second, as in chain_of_calls",
	"operator_through_two_twice":   "app gets two actions with different updates. Quint gives them one effect, and goint finds that x is updated twice",
}

// otherCalls are the specs of EffectCalls in which Quint and goint find different mistakes, and why.
var otherCalls = map[string]string{
	"then":                      "Quint says for every then and reps that it reads the state, so a pure def cannot have one",
	"reps":                      "the same as then",
	"reps_uses":                 "the same as then",
	"oneOf":                     "goint refuses a nondet in a def or a val, as with nondet_in_val",
	"oneOf 0 reads":             "the same as oneOf",
	"apalache_generate":         "the same as oneOf",
	"apalache_generate 0 reads": "the same as oneOf",
	"enabled":                   "only a temporal definition can have it, as with the spec enabled",
	"enabled 0 reads":           "the same as enabled",
	"enabled 0 updates":         "the same as enabled",
	"enabled_assign":            "the same as enabled",
	"enabled_assign 0 reads":    "the same as enabled",
	"always":                    "the same as enabled. A def can have it for Quint if there is no variable in it",
	"eventually":                "the same as always",
	"next":                      "the same as always",
	"orKeep":                    "the same as always",
	"mustChange":                "the same as always",
	"weakFair":                  "the same as always",
	"strongFair":                "the same as always",
	"leadsTo":                   "the same as always",
	"enabled 0 temporal":        "goint refuses the temporal definition, too",
	"enabled_assign 0 temporal": "the same as enabled 0 temporal",
	"weakFair 0 temporal":       "the same as enabled 0 temporal",
	"strongFair 0 temporal":     "the same as enabled 0 temporal",
}

// checkEffects returns the mistakes in the effects of a spec, which has no others.
func checkEffects(t *testing.T, text string) syntax.Errors {
	t.Helper()
	p := loadText(t, text)
	info, err := types.Check(p)
	if err != nil {
		t.Fatal(err)
	}
	var errs syntax.Errors
	if err := lower.Check(p, info); err != nil && !errors.As(err, &errs) {
		t.Fatal(err)
	}
	return errs
}

func recordedEffects(t *testing.T) Effects {
	t.Helper()
	var out Effects
	readJSON(t, "testdata/effects.want.json", &out)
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
			errs := checkEffects(t, s.Text)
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
	for name, text := range calls {
		errs := checkEffects(t, text)
		w, ok := want.Calls[name]
		if g := FaultText(text, FaultsOf(errs)); (g == w) == (otherCalls[name] != "") || !ok {
			t.Errorf("%s: Quint: %s. goint: %s, %v\n%s", name, w, g, errs, text)
		}
	}
}
