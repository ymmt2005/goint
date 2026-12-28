package conformance

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// operators returns the module of operators.qnt, with the names of its cases.
func operators(t *testing.T) (*resolve.Program, *resolve.Module, []string) {
	t.Helper()
	p := load(t, "operators.qnt")
	m, err := p.Main("operators")
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, d := range m.Decls {
		if d.Kind == syntax.OpDef && strings.HasPrefix(d.Name, "c_") {
			names = append(names, d.Name)
		}
	}
	return p, m, names
}

// valuesIn evaluates definitions, and returns the values or errors as text.
func valuesIn(t *testing.T, p *resolve.Program, m *resolve.Module, names []string, o exec.Options) map[string]string {
	t.Helper()
	all, err := EvaluateIn(p, m, nil, names, o)
	if err != nil {
		t.Fatal(err)
	}
	out := map[string]string{}
	for name, v := range all {
		out[name] = fmt.Sprint(v)
	}
	return out
}

const tooLarge = "[QNT501]"

// TestLimitsOperators evaluates the cases of the suite with small limits. They may refuse a case, but not change its result.
func TestLimitsOperators(t *testing.T) {
	p, m, names := operators(t)
	want := valuesIn(t, p, m, names, exec.Options{})
	refused, answered := 0, 0
	for _, limits := range [][2]int{{1 << 24, 0}, {1, 0}, {2, 1}, {3, 0}, {4, 4}, {6, 2}, {10, 3}, {30, 10}} {
		undo := value.SetLimits(limits[0], limits[1])
		got := valuesIn(t, p, m, names, exec.Options{})
		undo()
		for _, name := range names {
			if strings.HasPrefix(got[name], tooLarge) {
				refused++
			} else if answered++; got[name] != want[name] {
				t.Errorf("%s with the limits %v: %s, want %s", name, limits, got[name], want[name])
			}
		}
	}
	if refused < 50 || answered < 500 {
		t.Errorf("%d answers, and %d are refused", answered, refused)
	}
}

// TestGrowingValues has loops that double a value each time.
func TestGrowingValues(t *testing.T) {
	defer value.SetLimits(1000, 10)()
	p, m, err := specgen.Load(map[string]string{"main.qnt": `module main {
  pure val growConcat = 1.to(20).fold(List(1), (s, i) => s.concat(s))
  pure val growAppend = 1.to(1500).fold(List(), (s, i) => s.append(i))
  pure val growUnion = 1.to(20).fold(Set(), (s, i) => s.union((i * 100).to((i + 1) * 100)))
}`})
	if err != nil {
		t.Fatal(err)
	}
	for name, got := range valuesIn(t, p, m, []string{"growConcat", "growAppend", "growUnion"}, exec.Options{}) {
		if !strings.HasPrefix(got, tooLarge) {
			t.Errorf("%s: got %.100s", name, got)
		}
	}
}

// TestExistsEvaluatesAll has cases in which an error after a hit counts. The backends of Quint differ there, so TestOperators would accept both results.
func TestExistsEvaluatesAll(t *testing.T) {
	p, m, _ := operators(t)
	var names []string
	for _, name := range []string{"get", "nth", "head", "assert", "call", "named", "passed", "strict2"} {
		names = append(names, "c_exists_"+name)
	}
	for _, off := range offs() {
		for name, got := range valuesIn(t, p, m, names, exec.Options{Off: off}) {
			if !strings.HasPrefix(got, "[QNT") {
				t.Errorf("without %b, %s is %s and no error", off, name, got)
			}
		}
	}
}

// TestSeveralValuesForOneKey checks that a map is an error if a key has two values, in any order, and no error if they are the same.
func TestSeveralValuesForOneKey(t *testing.T) {
	for _, c := range []struct{ pairs, want string }{
		{"", "Map()"},
		{"(1, 5), (2, 5)", "Map(1 -> 5, 2 -> 5)"},
		{"(2, 5), (1, 5), (2, 5)", "Map(1 -> 5, 2 -> 5)"},
		{"(1, 5), (1, 3)", "1"},
		{"(1, 3), (1, 5)", "1"},
		{"(2, 3), (1, 3), (3, 1), (2, 4)", "2"},
	} {
		p, m, err := specgen.Load(map[string]string{"main.qnt": fmt.Sprintf("module main {\n pure val a = Map(%s)\n pure val b = Set(%s).setToMap()\n}", c.pairs, c.pairs)})
		if err != nil {
			t.Fatal(err)
		}
		got := valuesIn(t, p, m, []string{"a", "b"}, exec.Options{})
		for name, operator := range map[string]string{"a": "Map", "b": "setToMap"} {
			want := c.want
			if !strings.HasPrefix(want, "Map") {
				want = "[QNT501] Called '" + operator + "' with several values for the key " + want
			}
			if got[name] != want {
				t.Errorf("%s(%s): got %s, want %s", operator, c.pairs, got[name], want)
			}
		}
	}
}

// builtIns returns the names of all operators of Quint.
func builtIns(t *testing.T) []string {
	t.Helper()
	b, err := os.ReadFile("testdata/builtins.json")
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	if err := json.Unmarshal(b, &names); err != nil {
		t.Fatal(err)
	}
	if len(names) < 70 {
		t.Errorf("only %d operators", len(names))
	}
	return names
}

// TestExecKnowsAllOperators calls each operator of Quint. goint must have it, or say why not.
func TestExecKnowsAllOperators(t *testing.T) {
	calls, err := builtInCalls("types.txt", t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	ran := 0
	for _, name := range builtIns(t) {
		if slices.Contains([]string{"Int", "Nat", "Bool", "assign"}, name) {
			// The first ones are no calls, and all models have an assign.
			continue
		}
		write := calls[strings.Replace(name, "::", "_", 1)]
		if write == nil {
			t.Errorf("no call of %s", name)
			continue
		}
		text := fmt.Sprintf("module main {\n type T = A(bool) | B\n var x: int\n var y: int\n var z: int\n action init = all { x' = 0, y' = 0, z' = 0 }\n run aTest = %s\n}",
			"init.then({ val r = "+write(func(s string) string { return s })+" init })")
		if slices.Contains([]string{"actionAll", "actionAny", "then", "reps", "expect", "fail", "oneOf", "apalache::generate"}, name) {
			text = strings.Replace(text, "val r = ", "action r = ", 1)
		}
		if property := map[string]string{
			"always": "always(x == 0)", "eventually": "eventually(x == 0)", "leadsTo": "x == 0 leadsTo x == 0", "weakFair": "weakFair(init, x)", "strongFair": "strongFair(init, x)",
			"enabled": "always(enabled(init))", "next": "always((next(x) == 0).orKeep(x))", "orKeep": "always(init.orKeep(x))", "mustChange": "not(eventually(init.mustChange(x)))",
		}[name]; property != "" {
			text := fmt.Sprintf("module main {\n var x: int\n action init = x' = 0\n temporal property = %s\n}", property)
			p, m, err := specgen.Load(map[string]string{"main.qnt": text})
			if err == nil {
				var got string
				if got, err = decide(t.Context(), p, m, "init", "property"); err == nil && got != Holds {
					err = errors.New(got)
				}
			}
			if err != nil {
				t.Errorf("%s: %v", name, err)
			}
			ran++
			continue
		}
		p, m, err := specgen.Load(map[string]string{"main.qnt": text})
		if err == nil {
			var program *core.Program
			if program, err = compile.ForTests(p, m, []string{"aTest"}); err == nil {
				_, err = exec.New(program, exec.Options{Runs: true, Tests: true})
			}
		}
		if err != nil && (strings.Contains(err.Error(), "does not know") || !strings.Contains(err.Error(), "not supported")) {
			t.Errorf("%s: %v", name, err)
		}
		if err == nil {
			ran++
		}
	}
	if ran < 60 {
		t.Errorf("only %d operators work", ran)
	}
}

// notInSuite are the operators that goint does not have.
var notInSuite = []string{
	"allLists", "apalache::generate", "enabled", "eventually", "leadsTo", "mustChange", "next", "orKeep", "strongFair", "weakFair",
}

// TestSuiteUsesAllOperators keeps the suite complete: each operator that works must be compared with Quint.
func TestSuiteUsesAllOperators(t *testing.T) {
	used := map[string]bool{}
	var walk func(e *syntax.Expr)
	walk = func(e *syntax.Expr) {
		if e == nil {
			return
		}
		used[e.Name] = true
		for _, a := range e.Args {
			walk(a)
		}
		if e.Def != nil {
			walk(e.Def.Expr)
		}
		walk(e.Body)
	}
	for _, file := range []string{"operators.qnt", "models.qnt", "verify.qnt", "tests.qnt", "traces.qnt"} {
		for _, m := range load(t, file).Modules {
			for _, d := range m.Decls {
				walk(d.Expr)
			}
		}
	}
	for _, name := range builtIns(t) {
		if !used[name] && !slices.Contains(notInSuite, name) {
			t.Errorf("no case uses %s", name)
		}
	}
	for _, name := range notInSuite {
		if used[name] {
			t.Errorf("a case uses %s", name)
		}
	}
}
