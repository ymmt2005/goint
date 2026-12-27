package conformance

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// typeDeviations are the specs of types.txt that goint and Quint do not judge in the same way, and why. The
// value says what goint does.
var typeDeviations = map[string]struct {
	accepts bool
	reason  string
}{
	"export_prefix_of_two":                             {true, "Quint exports only one of two modules with the same prefix"},
	"export_instance_named_like_its_module_and_import": {false, "the name can be that of the instance or of the module. Quint takes the module, and then its constant has no value"},
	"assume_no_boolean":                                {false, "Quint checks an assumption only if another definition follows it"},
	"inner_annotated_generic":                          {true, "Quint gives an operator inside an expression one type if it has an annotation"},
	"inner_values_of_record":                           {false, "it multiplies a string. Quint takes the type of a field for any type, if a value before it was another field"},
	"state_generic_wrong_use":                          {false, "Quint does not look at inv again after it knows that s has strings"},
	"same_variants_result":                             {true, "Quint takes the constructors Ok and Err of Result for those of the type Same in another module"},
	"same_variants_result_fixed":                       {true, "the same as same_variants_result"},
	"more_field_twice_in_call":                         {false, "the parser of Quint refuses this with braces, and then its checker takes the first field"},
	"too_general_after_inner_value":                    {false, "it adds 1 to a string. Quint forgets that v has the type a after x"},
	"too_general_type_known_later":                     {false, "the annotation of g is wrong in both, but Quint does not know the type of i yet"},
	"import_no_definition":                             {true, "Quint compares the names T and N::T, and not what they stand for"},
	"import_no_definition_two":                         {false, "the same as import_no_definition: these are two types with one name"},
	"alias_of_name_with_parameter":                     {true, "Quint forgets the parameters of an alias if there is only a name on its right side"},
	"match_built_in":                                   {true, "Quint wants to know that g is an operator before it finds out"},
	"match_one_variant_other_case":                     {false, "Quint does not notice that a type has no other variant if it has one"},
	"record_type_double_field_wrong":                   {false, "a field has two types. Quint takes the first"},
	"alias_row_other_field":                            {false, "the same as record_type_double_field_wrong"},
	// The result of an operator cannot be an operator. The type checker of Quint does not know this rule, and its effect checker misses some of these.
	"result_operator":                        {false, "it gives an operator"},
	"operator_in_if":                         {false, "it gives an operator"},
	"identity":                               {false, "it gives an operator"},
	"identity_reads":                         {false, "it gives an operator"},
	"operator_beside_unused_value":           {false, "it gives an operator"},
	"operator_beside_unused_argument":        {false, "it gives an operator"},
	"operator_beside_unused_value_in_fold":   {false, "it gives an operator"},
	"gives_back_parameter":                   {false, "it gives an operator"},
	"operator_from_parameter":                {false, "it gives an operator"},
	"operator_from_parameter_other_variable": {false, "it gives an operator"},
	"operator_from_parameter_twice":          {false, "it gives an operator"},
	"operator_from_parameter_in_val":         {false, "it gives an operator"},
	"operator_from_parameter_in_condition":   {false, "it gives an operator"},
	"operator_from_parameter_in_pure":        {false, "it gives an operator"},
	"operator_from_parameter_reads":          {false, "it gives an operator"},
	"operator_from_parameter_again":          {false, "it gives an operator"},
	"operator_from_parameter_again_twice":    {false, "it gives an operator"},
	"operator_from_parameter_of_other":       {false, "it gives an operator"},
	"operator_from_lambda":                   {false, "it gives an operator"},
	"operator_from_name":                     {false, "it gives an operator"},
	"operator_from_block":                    {false, "it gives an operator"},
	"operator_from_if":                       {false, "it gives an operator"},
	"operator_from_if_of_names":              {false, "it gives an operator"},
	"operator_from_match":                    {false, "it gives an operator"},
	"operator_from_fold":                     {false, "it gives an operator"},
	"operator_through_generic_only":          {false, "it gives an operator"},
	"operator_from_given_builtin":            {false, "it gives an operator"},
	"operator_from_constant":                 {false, "it gives an operator"},
	"operator_from_annotated":                {false, "it gives an operator"},
	"operator_beside_a_text":                 {false, "it gives an operator"},
	"operator_from_reps":                     {false, "it gives an operator"},
}

// otherTypes are the specs in which both find types, but not the same.
var otherTypes = map[string]string{
	"match_case_twice":                 "nothing uses the second case, and Quint leaves its type open",
	"inner_of_generic_value":           "the same as inner_annotated_generic. The only use of g is with an int",
	"inner_same_name_as_result":        "the variables of g and f have one name. Quint gives a value of the one to the other afterwards",
	"value_of_two_fields":              "Quint takes the type of m for any type, as in inner_values_of_record",
	"state_variable_name_shared_right": "the same as state_generic_later",
	"state_generic_later":              "Quint does not go back to a definition when it learns more about a variable",
}

// upstream says for which specs of the repository of Quint the types are known to differ. The reasons are those of
// the specs of types.txt.
var upstream = map[string]string{
	"apply_state_machine.qnt":      "inner_of_generic_value",
	"pruning_state_machine.qnt":    "inner_of_generic_value",
	"instantiatable_tree.qnt":      "inner_of_generic_value",
	"tree_test.qnt":                "inner_of_generic_value",
	"proofs_test.qnt":              "inner_of_generic_value",
	"test_all.qnt":                 "inner_of_generic_value",
	"KSetAgreementConsensus.qnt":   "value_of_two_fields",
	"_1090recordDestructuring.qnt": "value_of_two_fields",
	"inferredStateVar.qnt":         "state_generic_later",
	"tendermint.qnt":               "state_generic_later",
	"tendermintTest.qnt":           "state_generic_later",
}

// otherPlaces are the specs in which both find a mistake, but not at the same place.
var otherPlaces = map[string]string{
	"too_general_inside":               "Quint has it at the outer definition, whose annotation is too general, and goint where this matters",
	"inner_name_of_outer":              "the same as too_general_inside",
	"too_general_inner_variable_left":  "the same as too_general_inside",
	"too_general_inner_variable_right": "the same as too_general_inside",
	"too_general_inner_row_left":       "the same as too_general_inside",
	"too_general_inner_row_right":      "the same as too_general_inside",
	"too_general_inner_twice":          "the same as too_general_inside",
	"too_general_inner_result":         "the same as too_general_inside",
	"inner_name_two_levels_only_there": "the same as too_general_inside",
	"state_generic_wrong":              "either of the two actions can be the wrong one",
	"instance_generic":                 "either of the two instances can be the wrong one",
}

// compareTypes compares the types of a spec.
func compareTypes(t *testing.T, p *resolve.Program, info *types.Info, want Tree) (same bool) {
	t.Helper()
	got := TypesOf(p, info)
	same = len(got) == len(want)
	for name, want := range want {
		for _, l := range without(want, got[name]) {
			same = false
			t.Logf("only Quint has in %s: %s", name, l)
		}
		for _, l := range without(got[name], want) {
			same = false
			t.Logf("only goint has in %s: %s", name, l)
		}
	}
	return same
}

// foundBy reports whether Quint has a mistake at the place of one of these. It puts some at the name of the
// definition, or at the whole call.
func foundBy(want []Mistake, got syntax.Errors) bool {
	for _, e := range got {
		line, _ := e.Pos.Line()
		for _, m := range want {
			start, _ := syntax.Pos{File: e.Pos.File, Offset: m.Start}.Line()
			if m.File == filepath.Base(e.Pos.File.Path) && (start == line || m.Start <= e.Pos.Offset && e.End <= m.End) {
				return true
			}
		}
	}
	return false
}

// TestTypes compares the types of the specs here with those that Quint finds.
func TestTypes(t *testing.T) {
	b, err := os.ReadFile("testdata/types.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var suite Types
	if err := json.Unmarshal(b, &suite); err != nil {
		t.Fatal(err)
	}
	files, err := TypedFiles(".", "../../examples/oauth")
	if err != nil {
		t.Fatal(err)
	}
	specs, err := Specs("types.txt")
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range specs {
		if files[s.Name] != "" {
			t.Errorf("there are two specs %s", s.Name)
		}
		files[s.Name] = filepath.Join(t.TempDir(), s.Name+".qnt")
		if err := os.WriteFile(files[s.Name], []byte(s.Text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if len(files) != len(suite.Specs) {
		t.Errorf("%d specs are recorded, and there are %d", len(suite.Specs), len(files))
	}
	for name, path := range files {
		t.Run(name, func(t *testing.T) {
			want, ok := suite.Specs[name]
			if !ok {
				t.Fatal("not recorded")
			}
			p, err := resolve.Load(path)
			var info *types.Info
			if err == nil {
				info, err = types.Check(p)
			}
			if d, ok := typeDeviations[name]; ok {
				if (err == nil) != d.accepts {
					t.Errorf("goint says: %v, although %s", err, d.reason)
				}
				if (len(want.Mistakes) == 0) == d.accepts {
					t.Error("Quint agrees now, so this is no deviation any more")
				}
				return
			}
			var errs syntax.Errors
			switch {
			case (err == nil) != (len(want.Mistakes) == 0):
				t.Errorf("Quint finds the mistakes %v. goint: %v", want.Mistakes, err)
			case errors.As(err, &errs):
				if found := foundBy(want.Mistakes, errs); found == (otherPlaces[name] != "") {
					t.Errorf("Quint finds the mistakes %v. goint: %v. What is known: %q", want.Mistakes, err, otherPlaces[name])
				}
			default:
				if same := compareTypes(t, p, info, want.Types); same == (otherTypes[name] != "") {
					t.Errorf("the same types: %v. What is known: %q", same, otherTypes[name])
				}
			}
		})
	}
	for _, name := range slices.Concat(slices.Collect(maps.Keys(typeDeviations)), slices.Collect(maps.Keys(otherTypes)), slices.Collect(maps.Keys(otherPlaces))) {
		if files[name] == "" {
			t.Errorf("there is no spec %s", name)
		}
	}
}

// TestTypesCorpus compares the types of all expressions with the output of quint typecheck. The variable
// GOINT_TYPES names a file with lines of the form x.json x.qnt.
func TestTypesCorpus(t *testing.T) {
	list := os.Getenv("GOINT_TYPES")
	if list == "" {
		t.Skip("GOINT_TYPES is not set")
	}
	b, err := os.ReadFile(list)
	if err != nil {
		t.Fatal(err)
	}
	counts := map[string]int{}
	for l := range strings.FieldsFuncSeq(string(b), func(r rune) bool { return r == '\n' }) {
		output, path, _ := strings.Cut(l, " ")
		t.Run(filepath.Base(path), func(t *testing.T) {
			b, err := os.ReadFile(output)
			if err != nil {
				t.Fatal(err)
			}
			want, quintErr := TypesOfQuint(b)
			p, err := resolve.Load(path)
			if err != nil || quintErr != nil {
				if err == nil || quintErr == nil {
					t.Errorf("goint: %v. Quint: %v", err, quintErr)
				}
				counts["wrong syntax or names"]++
				return
			}
			info, err := types.Check(p)
			switch {
			case (err == nil) != (len(want.Mistakes) == 0):
				t.Errorf("Quint finds the mistakes %v. goint: %v", want.Mistakes, err)
			case err != nil:
				counts["wrong types"]++
			default:
				same, reason := compareTypes(t, p, info, want.Types), upstream[filepath.Base(path)]
				if same == (reason != "") {
					t.Errorf("the same types: %v. What is known: %q", same, reason)
				}
				counts[map[bool]string{true: "same types", false: "other types"}[same]]++
			}
		})
	}
	fmt.Println(counts)
}

// TestBuiltInTypes checks that types.txt has a case for the type of every built-in operator.
func TestBuiltInTypes(t *testing.T) {
	b, err := os.ReadFile("testdata/builtins.json")
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	if err := json.Unmarshal(b, &names); err != nil {
		t.Fatal(err)
	}
	specs, err := Specs("types.txt")
	if err != nil {
		t.Fatal(err)
	}
	i := slices.IndexFunc(specs, func(s Spec) bool { return s.Name == "built_in" })
	for _, n := range names {
		if text := " b_" + strings.ReplaceAll(n, "::", "_"); !strings.Contains(specs[i].Text, text+"(") && !strings.Contains(specs[i].Text, text+" ") {
			t.Errorf("there is no case for %s", n)
		}
	}
}
