package conformance

import (
	"encoding/json"
	"errors"
	"maps"
	"os"
	"slices"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/eval"
	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/value"
)

// deviations are the cases in which goint differs from Quint on purpose, and what it gives.
var deviations = map[string]struct{ result, reason string }{
	"c_local_nested":         {"42", "the same as c_twice_nested"},
	"c_set_to_map_again":     {"QNT501", "several values for one key: the backends of Quint and TLC take different ones"},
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

// TestOperators compares every expression of operators.qnt with Quint. If the backends of
// Quint differ, goint must agree with one of them.
func TestOperators(t *testing.T) {
	b, err := os.ReadFile("testdata/operators.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var suite Suite
	if err := json.Unmarshal(b, &suite); err != nil {
		t.Fatal(err)
	}
	spec, err := ir.ReadFile("testdata/operators.ir.json")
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
			m, err := eval.Compile(spec, name)
			if err != nil {
				t.Fatal(err)
			}
			var got Result
			v, err := m.Worker(new(atomic.Bool)).Eval(name, nil)
			if e := (*value.Error)(nil); errors.As(err, &e) {
				got.Error = e.Code
			} else if err != nil {
				t.Fatal(err)
			} else {
				got.Value = v.String()
			}
			if d, ok := deviations[name]; ok {
				if got.Value+got.Error != d.result {
					t.Errorf("got %+v (%v), want %s, because %s", got, err, d.result, d.reason)
				}
				for backend, r := range suite.Cases[name] {
					if r == got {
						t.Errorf("the backend %s agrees now, so this is no deviation any more", backend)
					}
				}
				return
			}
			for _, want := range suite.Cases[name] {
				if got == want {
					return
				}
			}
			t.Errorf("got %+v (%v), but Quint %s gives %+v", got, err, suite.Quint, suite.Cases[name])
		})
	}
}
