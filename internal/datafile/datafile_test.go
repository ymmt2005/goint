package datafile

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
)

// counter is a right module for histories. The tests replace parts of it.
const counter = `module main {
  var n: int
  var kind: int
  action historyInit = all { n' = 0, kind' = 0 }
  action historyStep = all { n < 3, n' = n + 1, kind' = n + 1 }
  invariant small = n < 4
}`

func TestMistakes(t *testing.T) {
	cases := func(def string) string { return "module main {\n  var v: int\n  " + def + "\n}" }
	with := func(oldNew ...string) string {
		for i := 0; i < len(oldNew); i += 2 {
			if strings.Count(counter, oldNew[i]) != 1 {
				t.Fatalf("%q is not once in the module", oldNew[i])
			}
		}
		return strings.NewReplacer(oldNew...).Replace(counter)
	}
	// pairs is the module without a variable kind.
	pairs := func(oldNew ...string) string {
		text := with("  var kind: int\n", "", ", kind' = 0", "", ", kind' = n + 1", "")
		for i := 0; i < len(oldNew); i += 2 {
			if strings.Count(text, oldNew[i]) != 1 {
				t.Fatalf("%q is not once in the module", oldNew[i])
			}
		}
		return strings.NewReplacer(oldNew...).Replace(text)
	}
	stepping := func(step string) string {
		return "module main {\n  var n: int\n  action go(s) = n' = 1\n  action two(s, k) = { nondet s = Set(k).oneOf() n' = s }\n  action historyInit = n' = 0\n  action historyStep = " + step + "\n}"
	}
	for _, c := range []struct {
		text      string
		histories bool
		want      string
	}{
		{cases("pure val case = [1]"), false, "the module main has no definition pure val cases"},
		{cases("var cases: int"), false, "the module main has no definition pure val cases"},
		{cases("pure def cases(n) = n"), false, "main.qnt:3:3: cases is defined with pure def, and needs pure val"},
		{cases("action cases = v' = 1"), false, "cases is defined with action"},
		{cases("val cases = Set(v)"), false, "Variable v not set"},
		{cases("pure val cases = Set(1).map(x => 1 / 0)"), false, "main.qnt:3:36: [QNT503] Division by zero"},
		{cases("pure val cases = Set(1, true)"), false, "[QNT000]"},
		{cases("pure val cases = Set()"), false, "the module main has no cases: cases is empty, so a test would test nothing"},
		{cases("pure val cases = []"), false, "the module main has no cases"},
		{cases("pure val cases = 5.to(1)"), false, "the module main has no cases"},
		{cases("pure val cases = Set(1, 2).exclude(1.to(3))"), false, "the module main has no cases"},
		{cases("pure val cases = Int"), false, "The infinite set Int has too many elements"},
		{cases("pure val cases = Set({ a: Nat })"), false, "The infinite set Nat has too many elements"},
		{cases("pure val cases = 1.to(2^40)"), false, "has too many elements"},
		{cases("pure val cases = [Map((1, 2) -> 3)]"), false, "a map has the key (1, 2). The keys of an object in JSON are texts"},
		{cases("pure val cases = [Map(true -> 3)]"), false, "a map has the key true"},
		{cases("type T = A(int) | B\n  pure val cases = [Map(B -> 3, A(1) -> 2)]"), false, "a map has the key A(1)"},
		{cases("assume a = 1 > 2\n  pure val cases = [1]"), false, "a"},
		{cases("module other"), false, "[QNT000]"},

		{with("historyInit", "init"), true, "the module main has no definition action historyInit"},
		{with("historyStep", "step"), true, "the module main has no definition action historyStep"},
		{with("action historyStep = all { n < 3, n' = n + 1, kind' = n + 1 }", "val historyStep = true"), true, "historyStep is defined with val, and needs action"},
		{pairs("n < 3", "false"), true, "the module main has no histories: historyStep allows no step"},
		{pairs("var n", "var step", "n < 3", "step < 3", "n' = 0", "step' = 0", "n' = n + 1", "step' = step + 1", "n < 4", "step < 4"), true, "the module main has a variable step, and the histories need this name"},
		{pairs("action historyStep = all { n < 3, n' = n + 1 }", "action add(k) = { nondet k = Set(1).oneOf() n' = n + k }\n  action historyStep = all { n < 3, add(1) }"), true,
			"a step of the action add has two values with the name k, so a test could not tell them apart"},
		{pairs("  invariant", "  //goint:mutant one\n  invariant"), true, "main.qnt:5:3: [goint]"},
		{with("n' = 0", "nondet x = Set(0, 1).oneOf() n' = x"), true, "historyInit allows 2 states, and a history needs one to start from"},
		{with("n < 3", "false"), true, "no step leads to another kind"},
		{with("kind' = n + 1", "kind' = kind"), true, "no step leads to another kind"},
		{with("n < 4", "n < 2"), true, "[violation] small: false after 2 steps, so there are no histories"},
		{with("n < 4", "1 / (n - 2) < 9"), true, "in the property small, after 2 steps"},
		{with("n' = n + 1", "n' = 1 / n"), true, "in the step, after 0 steps"},
		{with("n' = 0", "n' = 1 / 0"), true, "in the initial action"},
		{stepping("go(Nat)"), true, "goint cannot write the value s of the action go: The infinite set Nat has too many elements"},
		{stepping("go(1.to(40).powerset())"), true, "goint cannot write the value s of the action go: The powerset has too many elements"},
		{stepping("go(Map((1, 2) -> 3))"), true, "goint cannot write the value s of the action go: a map has the key (1, 2)"},
		{stepping("two(1, 2)"), true, "a step of the action two has two values with the name s"},
		{with("var n: int", "var n: (int, int) -> int", "n' = 0", "n' = Map((1, 2) -> 0)", "n < 3", "kind < 3", "n' = n + 1", "n' = n", "kind' = n + 1", "kind' = kind + 1", "n < 4", "true"), true,
			"goint cannot write the variable n: a map has the key (1, 2)"},
	} {
		d, err := makeText(t, c.text, c.histories)
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("got %v, %v, want %q for\n%s", d, err, c.want, c.text)
		}
	}
	// For a module with a variable kind, a limit would do nothing.
	if _, err := Make(t.Context(), Options{File: "main.qnt", Histories: true, MaxSteps: 5, Read: func(string) ([]byte, error) { return []byte(counter), nil }}); err == nil || !strings.HasPrefix(err.Error(), "MaxSteps does nothing here") {
		t.Errorf("a limit for a module with a variable kind: got %v", err)
	}
	for _, o := range []Options{{MaxSteps: -1, Histories: true}, {MaxSteps: 5}} {
		o.File, o.Read = "main.qnt", func(string) ([]byte, error) { return []byte(counter), nil }
		if _, err := Make(t.Context(), o); err == nil || !strings.HasPrefix(err.Error(), "MaxSteps is") {
			t.Errorf("the limit %d: got %v", o.MaxSteps, err)
		}
	}
	if d, err := makeText(t, counter, true); err != nil || d.Summary != "1 history with 4 kinds of steps, from 4 states" {
		t.Errorf("the module without a change: got %v, %v", d, err)
	}
}

// TestMistakeInMutant checks that nobody makes data from a spec with a wrong mutant, also if it is in another file.
func TestMistakeInMutant(t *testing.T) {
	const wrong = "\n  //goint:mutant more\n  //@breaks small\n  //@- 7\n  pure val N = 3\n"
	for name, files := range map[string]map[string]string{
		"main.qnt": {"main.qnt": "module main {" + wrong + "  pure val cases = Set(N)\n}"},
		"part.qnt": {"main.qnt": "module main {\n  import part.* from \"./part\"\n  pure val cases = Set(N)\n}", "part.qnt": "module part {" + wrong + "}"},
	} {
		_, err := Make(t.Context(), Options{File: "main.qnt", Read: func(path string) ([]byte, error) { return []byte(files[filepath.Base(path)]), nil }})
		if err == nil || !strings.Contains(err.Error(), name+":2:3: [goint] the mutant \"more\": line 5 does not have the code") {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// TestTwoVariables checks that no variable hides another one. They would have the same name in the file.
func TestTwoVariables(t *testing.T) {
	_, err := makeText(t, `module part {
  const N: int
  var n: int
  action init = n' = N
}
module main {
  import part(N = 1) as a
  import part(N = 2) as b
  var kind: int
  action historyInit = all { a::init, b::init, kind' = 0 }
  action historyStep = all { kind < 1, a::init, b::init, kind' = 1 }
}`, true)
	if err == nil || !strings.Contains(err.Error(), "would have the same name n in the histories") {
		t.Errorf("got %v", err)
	}
}

func TestLimits(t *testing.T) {
	for _, c := range []struct {
		states int
		heap   uint64
		want   check.Limit
	}{{2, 0, check.StatesLimit}, {0, 1, check.HeapLimit}} {
		_, err := Make(t.Context(), Options{File: "main.qnt", Histories: true, Read: func(string) ([]byte, error) { return []byte(counter), nil }, MaxStates: c.states, MaxHeap: c.heap})
		if e := (*LimitError)(nil); !errors.As(err, &e) || e.Limit != c.want || !strings.Contains(err.Error(), "so there is no data") {
			t.Errorf("%+v: got %v", c, err)
		}
	}
}

// TestLines checks the lines of a file, which are for people.
func TestLines(t *testing.T) {
	for def, want := range map[string]string{
		"[1, 2]":                         "{\"version\": 1, \"cases\": [\n1,\n2\n]}\n",
		"Set((1, [2]))":                  "{\"version\": 1, \"cases\": [\n[1, [2]]\n]}\n",
		"7":                              "{\"version\": 1, \"cases\": 7}\n",
		"{ b: [1, 2], a: Set(4), c: 3 }": "{\"version\": 1, \"cases\": {\"a\": [\n4\n],\n\"b\": [\n1,\n2\n],\n\"c\": 3}}\n",
		"Map(1 -> [1, 2], 2 -> [])":      "{\"version\": 1, \"cases\": {\n\"1\": [1, 2],\n\"2\": []\n}}\n",
		"([1, 2], 3)":                    "{\"version\": 1, \"cases\": [[\n1,\n2\n],\n3]}\n",
		"[{ a: 1, b: [1, 2] }]":          "{\"version\": 1, \"cases\": [\n{\"a\": 1, \"b\": [1, 2]}\n]}\n",
	} {
		d, err := makeText(t, "module main {\n  pure val cases = "+def+"\n}", false)
		if err != nil || string(d.JSON) != want {
			t.Errorf("%s: got %s, %v, want %s", def, d.JSON, err, want)
		}
	}
	d, err := makeText(t, counter, true)
	if want := "{\"version\": 1, \"histories\": [\n[{\"n\": 0},\n {\"n\": 1},\n {\"n\": 2},\n {\"n\": 3}]\n]}\n"; err != nil || string(d.JSON) != want {
		t.Errorf("got %s, %v, want %s", d.JSON, err, want)
	}
}

// TestTables checks the rule for cases: a set, a list and a map are tables, a record, a tuple and a variant can hold them, and none may be empty.
func TestTables(t *testing.T) {
	empty := map[string]string{
		"a set": "Set()", "a list": "[]", "a map": "Map()", "an interval": "5.to(1)", "filtered": "Set(1, 2).filter(x => x > 5)", "a map of nothing": "Set(1).filter(x => x > 5).mapBy(x => x)",
		"tuples": "tuples(Set(1), Set(2).filter(x => x > 5))",
	}
	// holders put a table into something, at a path.
	holders := map[string][2]string{
		"alone": {"%s", ""}, "a record": {"{ b: 1, a: %s }", ".a"}, "beside a full one": {"{ a: %s, b: [1] }", ".a"}, "deep": {"{ b: { c: %s } }", ".b.c"},
		"a tuple": {"([1], %s)", "._2"}, "a variant": {"A(%s)", ".A"}, "all": {"{ a: { b: (1, A(%s)) } }", ".a.b._2.A"},
	}
	makeCases := func(value string) (*Data, error) {
		return makeText(t, "module main {\n  type T[a] = A(a) | B\n  pure val cases = "+value+"\n}", false)
	}
	for name, table := range empty {
		for in, h := range holders {
			want := "the module main has no cases: cases" + h[1] + " is empty, so"
			if d, err := makeCases(strings.Replace(h[0], "%s", table, 1)); err == nil || !strings.Contains(err.Error(), want) {
				t.Errorf("%s, %s: got %v, %v, want %q", name, in, d, err, want)
			}
		}
	}
	for value, want := range map[string]string{
		"Set(1, 2)": "2 cases", "[7]": "1 case", "Map(1 -> 2, 2 -> 3)": "2 cases", "{ a: [1, 2], b: { c: Set(3) }, d: 4 }": "3 cases", "([1], [2, 3])": "3 cases", "A([1, 2])": "2 cases",
		// In a case, a table can be empty. It is an input or an answer there.
		"[Set()]": "1 case", "Map(1 -> Set())": "1 case", "Set({ in: [], want: Map() })": "1 case",
		// Without a table, there is one case, such as a limit that the code has, too.
		"7": "1 case", "{ limit: 7, name: \"\" }": "1 case", "\"\"": "1 case",
	} {
		if d, err := makeCases(value); err != nil || d.Summary != want {
			t.Errorf("%s: got %v, %v, want %s", value, d, err, want)
		}
	}
}

// TestUnchecked checks that goint names the invariants that it has not checked.
func TestUnchecked(t *testing.T) {
	const design = `module design {
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
  invariant small = n < 2
}
module main {
  import design%s
  var kind: int
  action historyInit = all { %sinit, kind' = 0 }
  action historyStep = all { %sstep, kind' = kind + 1 }
}`
	d, err := makeText(t, fmt.Sprintf(design, " as d", "d::", "d::"), true)
	if err != nil || fmt.Sprint(d.Unchecked) != "[d::small]" {
		t.Errorf("with a prefix: got %+v, %v", d, err)
	}
	if _, err := makeText(t, fmt.Sprintf(design, ".*", "", ""), true); err == nil || !strings.Contains(err.Error(), "[violation] small") {
		t.Errorf("without a prefix: got %v", err)
	}
	if d, err := makeText(t, counter, true); err != nil || len(d.Unchecked) > 0 {
		t.Errorf("without an import: got %+v, %v", d, err)
	}
}
