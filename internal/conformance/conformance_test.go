package conformance

import (
	"encoding/json"
	"maps"
	"os"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/value"
)

// deviations are the cases in which goint differs from Quint on purpose, and what it gives.
var deviations = map[string]struct{ result, reason string }{
	"c_local_nested":         {"42", "the same as c_twice_nested"},
	"c_set_to_map_again":     {"QNT501", "several values for one key: the evaluators of Quint and TLC take different ones"},
	"c_mk_map_twice":         {"QNT501", "the same as c_set_to_map_again: here the evaluators take the last one, and TLC the first one in its own order"},
	"c_mk_map_twice_name":    {"QNT501", "the same as c_mk_map_twice"},
	"c_fold_numbers":         {"[-2, 3, 10]", "Quint leaves the order open. goint and TLC sort the numbers"},
	"c_fold_variants":        {"[No(2), Yes(1)]", "Quint leaves the order open. goint sorts by the alphabet"},
	"c_div_neg":              {"-4", "TLC rounds down, and the evaluators round towards zero"},
	"c_div_neg2":             {"-4", "the same as c_div_neg"},
	"c_mod_neg":              {"2", "the same as c_div_neg"},
	"c_mod_ring":             {"4", "the same as c_div_neg"},
	"c_mod_neg2":             {"QNT503", "TLC wants a positive number on the right side of %"},
	"c_huge_in_tuple":        {"QNT501", "a set inside another value must be listed, and this one is too large"},
	"c_twice_nested":         {"9", "a nested call of an operator with an operator as its argument overwrites the parameter of the outer call in both backends of Quint. TLC gives 9 as well"},
	"c_infinite_finite":      {"(false, false)", "the documentation of isFinite says so"},
	"c_infinite_powerset":    {"QNT501", "it is infinite, but both backends say that it is finite"},
	"c_infinite_one_map":     {"1", "the only map without keys. Both backends fail, since they ask for the size of Int first"},
	"c_infinite_in_tuples":   {"false", "an infinite set is no part of a finite one. Both backends try to list it"},
	"c_infinite_in_maps":     {"false", "the same as c_infinite_in_tuples"},
	"c_infinite_in_powerset": {"false", "the same as c_infinite_in_tuples"},
	"c_infinite_times_none":  {"0", "there is no tuple without a second element. Both backends ask for the size of Int first"},
	"c_infinite_exclude":     {"Set()", "goint only asks which elements the infinite set has. Both backends try to list it"},
	"c_infinite_intersect":   {"Set((1, 1))", "the same as c_infinite_exclude"},
	"c_infinite_no_lists":    {"Set([])", "the only list without elements. Both backends refuse Int first"},
	"c_huge_keys":            {"QNT501", "goint lists the keys of a map, and these are too many"},
	"c_name_map":             {"Set(1, 2)", "the backends of Quint cannot take a built-in operator by its name, although the type checker accepts it"},
	"c_name_fold":            {"6", "the same as c_name_map"},
}

// tlcDeviations are the cases in which goint differs from TLC, and why.
var tlcDeviations = map[string]string{
	"c_fold_names":           "TLC orders names by their first appearance, and goint by the alphabet",
	"c_fold_variants":        "the same as c_fold_names",
	"c_fold_records":         "the same as c_fold_names, for the names of fields",
	"c_mk_map_twice_name":    "the same as c_mk_map_twice",
	"c_arg_strict":           "TLC does not evaluate an argument or an element that cannot change the result. goint and the evaluators do",
	"c_exists_assert":        "the same as c_arg_strict",
	"c_exists_call":          "the same as c_arg_strict",
	"c_exists_get":           "the same as c_arg_strict",
	"c_exists_head":          "the same as c_arg_strict",
	"c_exists_named":         "the same as c_arg_strict",
	"c_exists_nth":           "the same as c_arg_strict",
	"c_exists_passed":        "the same as c_arg_strict",
	"c_exists_strict":        "the same as c_arg_strict",
	"c_forall_strict":        "the same as c_arg_strict",
	"c_map_set_missing":      "TLC leaves the map as it is if the key is missing",
	"c_set_by_missing":       "the same as c_map_set_missing",
	"c_replace_after":        "TLC leaves the list as it is if there is no such place",
	"c_replace_before":       "the same as c_replace_after",
	"c_slice_reversed":       "TLC gives an empty list",
	"c_assert_false":         "TLC takes a false assertion for false, and not for a mistake",
	"c_mk_map_twice":         "TLC takes the first one in its own order. goint refuses several values for one key",
	"c_set_to_map_again":     "the same as c_mk_map_twice",
	"c_add_big":              "TLC cannot handle numbers of more than 32 bits",
	"c_big_back":             "the same as c_add_big",
	"c_big_eq":               "the same as c_add_big",
	"c_calls_huge":           "the same as c_add_big",
	"c_div_edge":             "the same as c_add_big",
	"c_gte":                  "the same as c_add_big",
	"c_lt":                   "the same as c_add_big",
	"c_mul_big":              "the same as c_add_big",
	"c_mul_edge":             "the same as c_add_big",
	"c_neg_big":              "the same as c_add_big",
	"c_pow_big":              "the same as c_add_big",
	"c_pow_of_one":           "the same as c_add_big",
	"c_powerset_size":        "the same as c_add_big",
	"c_range_big":            "the same as c_add_big",
	"c_range_bigger":         "the same as c_add_big",
	"c_sub_big":              "the same as c_add_big",
	"c_to_huge_in":           "the same as c_add_big",
	"c_infinite_in_maps":     "TLC cannot compare this infinite set",
	"c_infinite_in_powerset": "the same as c_infinite_in_maps",
	"c_infinite_in_tuples":   "the same as c_infinite_in_maps",
	"c_infinite_maps":        "the same as c_infinite_in_maps",
	"c_infinite_subset":      "the same as c_infinite_in_maps",
	"c_infinite_tuples":      "the same as c_infinite_in_maps",
	"c_int_eq":               "the same as c_infinite_in_maps",
	"c_int_exclude":          "TLC goes through the finite set, and asks whether the infinite one has the element",
	"c_int_intersect":        "the same as c_int_exclude",
	"c_int_intersect2":       "the same as c_int_exclude",
	"c_infinite_powerset":    "this set is infinite. TLC says so, the evaluators of Quint call it finite, and goint cannot tell",
	"c_tuples_finite":        "this set is infinite, and TLC says so. goint gives the same as the evaluators",
	"c_huge_in_tuple":        "goint would have to list a set that is too large",
	"c_huge_keys":            "the same as c_huge_in_tuple",
	"c_name_fold":            "Quint cannot translate this built-in operator without its arguments",
	"c_field_comma":          "the name of the field has a comma, which TLA+ does not allow",
}

// TestOperators compares every expression of operators.qnt with Quint. If the evaluators of
// Quint differ, goint must agree with one of them. It must also agree with TLC.
func TestOperators(t *testing.T) {
	var suite Suite
	readJSON(t, "testdata/operators.want.json", &suite)
	p := load(t, "operators.qnt")
	main, err := p.Main("")
	if err != nil {
		t.Fatal(err)
	}
	names := slices.Sorted(maps.Keys(suite.Cases))
	if len(names) == 0 {
		t.Fatal("the suite has no cases")
	}
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			// A model of its own, so that one broken case does not hide the others.
			all, err := EvaluateIn(p, main, nil, []string{name}, exec.Options{})
			if err != nil {
				t.Fatal(err)
			}
			var got Result
			switch v := all[name].(type) {
			case *value.Error:
				got.Error, err = v.Code, v
			case value.Value:
				got.Value = v.String()
			}
			want := suite.Cases[name]
			agrees := got == want["typescript"] || got == want["rust"]
			switch d, ok := deviations[name]; {
			case ok && agrees:
				t.Error("an evaluator agrees now, so this is no deviation any more")
			case ok && got.Value+got.Error != d.result:
				t.Errorf("got %+v (%v), want %s, because %s", got, err, d.result, d.reason)
			case !ok && !agrees:
				t.Errorf("got %+v (%v), but Quint %s gives %+v", got, err, suite.Quint, want)
			}
			tlc, ok := want["tlc"]
			if !ok {
				t.Fatal("there is no result of TLC")
			}
			agrees = got.Error != "" && tlc.Error != "" || got.Value != "" && got.Value == tlc.Value
			switch reason, ok := tlcDeviations[name]; {
			case ok && agrees:
				t.Error("TLC agrees now, so this is no deviation any more")
			case !ok && !agrees:
				t.Errorf("got %+v (%v), but TLC gives %+v", got, err, tlc)
			case ok && reason == "":
				t.Error("there is no reason")
			}
		})
	}
}

func load(t *testing.T, path string) *resolve.Program {
	t.Helper()
	p, err := resolve.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func readJSON(t *testing.T, path string, to any) {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, to); err != nil {
		t.Fatal(err)
	}
}
