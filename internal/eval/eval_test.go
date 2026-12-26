package eval

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/value"
)

func read(t *testing.T, name string) *ir.Spec {
	t.Helper()
	spec, err := ir.ReadFile("../conformance/testdata/" + name + ".ir.json")
	if err != nil {
		t.Fatal(err)
	}
	return spec
}

// settings are ways to run a spec that must not change any result.
var settings = []struct {
	name               string
	weight, maxInlined int
}{
	{"a memo for every definition", 0, maxInlined},
	{"no memo", maxWeight + 1, maxInlined},
	{"no inlining", memoWeight, 0},
	{"a memo for every definition and no inlining", 0, 0},
}

func configure(t *testing.T, weight, inlined int) {
	w, i := memoWeight, maxInlined
	memoWeight, maxInlined = weight, inlined
	t.Cleanup(func() { memoWeight, maxInlined = w, i })
}

// TestSettingsOperators evaluates the cases of the conformance suite.
func TestSettingsOperators(t *testing.T) {
	spec := read(t, "operators")
	results := func(t *testing.T) map[string]string {
		out := map[string]string{}
		for _, d := range spec.Defs {
			if !strings.Contains(d.Name, "c_") {
				continue
			}
			m, err := Compile(spec, d.Name)
			if err != nil {
				t.Fatal(err)
			}
			// The second time, the results may come from a memo.
			w := m.Worker(new(atomic.Bool))
			for i := range 2 {
				v, err := w.Eval(d.Name, nil)
				got := fmt.Sprint(v, err)
				if i > 0 && got != out[d.Name] {
					t.Errorf("%s: %s, and then %s", d.Name, out[d.Name], got)
				}
				out[d.Name] = got
			}
		}
		return out
	}
	want := results(t)
	if len(want) < 100 {
		t.Fatalf("only %d cases", len(want))
	}
	for _, s := range settings {
		t.Run(s.name, func(t *testing.T) {
			configure(t, s.weight, s.maxInlined)
			for name, got := range results(t) {
				if got != want[name] {
					t.Errorf("%s: %s, want %s", name, got, want[name])
				}
			}
		})
	}
}

func modelNames(t *testing.T) []string {
	t.Helper()
	files, err := filepath.Glob("../conformance/testdata/*_model.ir.json")
	if err != nil || len(files) == 0 {
		t.Fatal("no models: ", err)
	}
	for i, f := range files {
		files[i] = strings.TrimSuffix(filepath.Base(f), ".ir.json")
	}
	return files
}

// TestSettingsActions runs the models of the conformance suite.
func TestSettingsActions(t *testing.T) {
	for _, name := range modelNames(t) {
		spec := read(t, name)
		// steps has the next states of every state.
		steps := func(t *testing.T) []string {
			m, err := Compile(spec, "q::init", "q::step")
			if err != nil {
				t.Fatal(err)
			}
			w := m.Worker(new(atomic.Bool))
			var out []string
			seen := map[string]bool{}
			var todo []State
			run := func(action string, s State) {
				var next []string
				for _, b := range m.Branches(action) {
					err := w.Next(b, s, func(n State) {
						text := fmt.Sprint(n)
						next = append(next, text)
						if !seen[text] {
							seen[text] = true
							todo = append(todo, slices.Clone(n))
						}
					})
					if err != nil {
						t.Fatal(err)
					}
				}
				out = append(out, fmt.Sprint(s, " to ", next))
			}
			run("q::init", nil)
			for i := 0; i < len(todo); i++ {
				run("q::step", todo[i])
			}
			return out
		}
		want := steps(t)
		for _, s := range settings {
			t.Run(name+"/"+s.name, func(t *testing.T) {
				configure(t, s.weight, s.maxInlined)
				if got := steps(t); !slices.Equal(got, want) {
					t.Errorf("got %d states and other steps than in the %d states before", len(got), len(want))
				}
			})
		}
	}
}

// TestSuiteUsesAllOperators keeps the conformance suite complete.
func TestSuiteUsesAllOperators(t *testing.T) {
	used := map[string]bool{}
	files, err := filepath.Glob("../conformance/testdata/*.ir.json")
	if err != nil {
		t.Fatal(err)
	}
	opcode := regexp.MustCompile(`"opcode":"([^"]+)"`)
	for _, file := range files {
		b, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range opcode.FindAllSubmatch(b, -1) {
			used[string(m[1])] = true
		}
	}
	for name := range operators {
		if !used[name] {
			t.Errorf("no case of the conformance suite uses %s", name)
		}
	}
}

// These build an IR that Quint would refuse, or that has just what a test needs.
func app(op string, args ...*ir.Expr) *ir.Expr { return &ir.Expr{Kind: "app", Opcode: op, Args: args} }
func ref(name string) *ir.Expr                 { return &ir.Expr{Kind: "name", Name: name} }
func num(i int) *ir.Expr {
	return &ir.Expr{Kind: "int", Value: json.RawMessage(strconv.Itoa(i))}
}
func lam(param string, body *ir.Expr) *ir.Expr {
	return &ir.Expr{Kind: "lambda", Params: []ir.Param{{Name: param}}, Expr: body}
}
func specOf(defs map[string]*ir.Expr) *ir.Spec {
	s := &ir.Spec{Vars: []string{"x", "y"}}
	for _, name := range slices.Sorted(maps.Keys(defs)) {
		s.Defs = append(s.Defs, &ir.Def{Name: name, Expr: defs[name]})
	}
	return s
}

// TestWrongAssignments has what the effect checker of Quint refuses. Without it, only this
// keeps a wrong next state out.
func TestWrongAssignments(t *testing.T) {
	set := func(name string, i int) *ir.Expr { return app("assign", ref(name), num(i)) }
	for _, c := range []struct {
		title  string
		action *ir.Expr
		want   string
	}{
		{"one is missing", app("actionAll", set("x", 1)), "Variable y not set"},
		{"twice", app("actionAll", set("x", 1), set("x", 1), set("y", 1)), "Variable x is assigned twice"},
		{"to a number", app("assign", num(1), num(2)), "must be a variable"},
		{"right", app("actionAll", set("x", 1), set("y", 1)), ""},
		{"a condition that is no Boolean", app("actionAll", num(1), set("x", 1), set("y", 1)), "must be a Boolean"},
		{"in a condition", app("actionAll", app("and", set("x", 1)), set("y", 1)), "needs an action"},
	} {
		m, err := Compile(specOf(map[string]*ir.Expr{"step": c.action}), "step")
		if err != nil {
			t.Fatal(err)
		}
		err = nil
		for _, b := range m.Branches("step") {
			err = errors.Join(err, m.Worker(new(atomic.Bool)).Next(b, State{num1, num1}, func(State) {}))
		}
		if (err == nil) != (c.want == "") || err != nil && !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: got %v, want %q", c.title, err, c.want)
		}
	}
}

var num1 = value.Value(value.Int(1))

func TestCompileRefuses(t *testing.T) {
	for _, c := range []struct {
		title string
		defs  map[string]*ir.Expr
		want  string
	}{
		{"temporal", map[string]*ir.Expr{"a": app("always", ref("x"))}, "always is not supported"},
		{"unknown operator", map[string]*ir.Expr{"a": app("noSuch", num(1))}, "unknown operator noSuch"},
		{"unknown name", map[string]*ir.Expr{"a": ref("noSuch")}, "unknown name noSuch"},
		{"number of arguments", map[string]*ir.Expr{"a": app("iadd", num(1))}, "iadd needs 2 arguments"},
		{"number of parameters", map[string]*ir.Expr{"a": app("f", num(1), num(2)), "f": lam("p", ref("p"))}, "f has 1 parameters"},
		{"field by name", map[string]*ir.Expr{"a": app("f", ref("field")), "f": lam("p", num(1))}, "field cannot be passed"},
		{"no literal", map[string]*ir.Expr{"a": app("field", num(1), num(2))}, "needs a literal"},
		{"a case that is no lambda", map[string]*ir.Expr{"a": app("matchVariant", num(1), &ir.Expr{Kind: "str", Value: json.RawMessage(`"A"`)}, num(2))}, "must be a lambda"},
		{"recursion", map[string]*ir.Expr{"a": ref("b"), "b": ref("a")}, "calls itself"},
		{"parameters", map[string]*ir.Expr{"a": lam("p", ref("p"))}, "a has parameters"},
		{"nothing", map[string]*ir.Expr{"b": num(1)}, "no definition a"},
	} {
		if _, err := Compile(specOf(c.defs), "a"); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: got %v, want an error with %q", c.title, err, c.want)
		}
	}
}

// TestReadsAreChecked plants a mistake into the analysis of a branch. The search would
// skip states wrongly, so Next must notice.
func TestReadsAreChecked(t *testing.T) {
	step := app("actionAll", app("assign", ref("x"), ref("y")), app("assign", ref("y"), num(1)))
	m, err := Compile(specOf(map[string]*ir.Expr{"step": step}), "step")
	if err != nil {
		t.Fatal(err)
	}
	b := m.Branches("step")[0]
	if !slices.Equal(b.Reads, []int{1}) {
		t.Fatalf("the branch reads %v", b.Reads)
	}
	b.Reads = nil
	defer func() {
		if r := recover(); r == nil || !strings.Contains(fmt.Sprint(r), "reads y") {
			t.Errorf("got %v", r)
		}
	}()
	_ = m.Worker(new(atomic.Bool)).Next(b, State{num1, num1}, func(State) {})
}

// TestKnowsAllOperators makes sure that no operator of Quint is forgotten.
func TestKnowsAllOperators(t *testing.T) {
	b, err := os.ReadFile("../conformance/testdata/builtins.json")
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
	for _, name := range names {
		_, supported := operators[name]
		if set := name == "Int" || name == "Nat" || name == "Bool"; !supported && !set && unsupported[name] == "" {
			t.Errorf("the operator %s of Quint is neither supported nor listed as unsupported", name)
		}
	}
}

// TestAssignToParameter has an operator that gets a lambda which uses the same operator.
func TestAssignToParameter(t *testing.T) {
	params := func(body *ir.Expr, names ...string) *ir.Expr {
		l := &ir.Expr{Kind: "lambda", Expr: body}
		for _, n := range names {
			l.Params = append(l.Params, ir.Param{Name: n})
		}
		return l
	}
	defs := map[string]*ir.Expr{
		"ap": params(app("f", ref("v")), "f", "v"),
		"step": app("actionAll",
			app("ap", params(app("ap", params(app("assign", ref("p"), ref("q")), "q"), num(7)), "p"), ref("y")),
			app("assign", ref("x"), ref("x"))),
	}
	m, err := Compile(specOf(defs), "step")
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, b := range m.Branches("step") {
		if err := m.Worker(new(atomic.Bool)).Next(b, State{num1, num1}, func(s State) { got = append(got, fmt.Sprint(s)) }); err != nil {
			t.Fatal(err)
		}
	}
	if !slices.Equal(got, []string{"[1 7]"}) {
		t.Errorf("got %v", got)
	}

	defs = map[string]*ir.Expr{"f": lam("g", app("f", ref("g"))), "step": app("f", lam("p", num(1)))}
	if _, err := Compile(specOf(defs), "step"); err == nil || !strings.Contains(err.Error(), "calls itself") {
		t.Errorf("got %v for a recursion", err)
	}
}

func TestTooManyCalls(t *testing.T) {
	defer func(n int) { maxExpanded = n }(maxExpanded)
	maxExpanded = 5
	call := app("f", lam("p", num(1)))
	defs := map[string]*ir.Expr{"f": lam("g", num(1)), "a": app("iadd", app("iadd", call, call), app("iadd", call, call))}
	if _, err := Compile(specOf(defs), "a"); err != nil {
		t.Error(err)
	}
	defs["a"] = app("iadd", defs["a"], app("iadd", call, call))
	if _, err := Compile(specOf(defs), "a"); err == nil || !strings.Contains(err.Error(), "too large") {
		t.Errorf("got %v", err)
	}
}

func TestTooDeepCalls(t *testing.T) {
	defer func(n int) { maxDepth = n }(maxDepth)
	defs := map[string]*ir.Expr{
		"f1": lam("g", app("f2", ref("g"))), "f2": lam("g", app("f3", ref("g"))), "f3": lam("g", app("g", num(1))),
		"a": app("f1", lam("p", ref("p"))),
	}
	maxDepth = 3
	if _, err := Compile(specOf(defs), "a"); err != nil {
		t.Error(err)
	}
	maxDepth = 2
	if _, err := Compile(specOf(defs), "a"); err == nil || !strings.Contains(err.Error(), "too large") {
		t.Errorf("got %v", err)
	}
}

// TestMemo checks that a memo compares the arguments, and not only their hashes, and that it
// does not keep a value that depends on the state.
func TestMemo(t *testing.T) {
	configure(t, 0, 0)
	defer func(m uint64) { memoMask = m }(memoMask)
	memoMask = 0
	m, err := Compile(specOf(map[string]*ir.Expr{
		"f": lam("p", app("iadd", ref("p"), num(1))),
		"a": app("iadd", app("imul", num(10), app("f", num(1))), app("f", num(2))),
		"b": ref("x"),
		"c": app("f", ref("y")),
	}), "a", "b", "c")
	if err != nil {
		t.Fatal(err)
	}
	w := m.Worker(new(atomic.Bool))
	if v, err := w.Eval("a", nil); err != nil || v.String() != "23" {
		t.Errorf("got %v (%v)", v, err)
	}

	m.defs["f"].body.expr = m.defs["b"].body.expr
	defer func() {
		if r := recover(); r == nil || !strings.Contains(fmt.Sprint(r), "depends on the state") {
			t.Errorf("got %v", r)
		}
	}()
	w = m.Worker(new(atomic.Bool))
	w.cur = State{num1, num1}
	m.defs["c"].body.expr(w, w.push(8))
}

// TestSeveralValuesForOneKey checks that a map is an error if a key has two values, in any order, and no error if they are the same.
func TestSeveralValuesForOneKey(t *testing.T) {
	pair := func(k, v int) *ir.Expr { return app("Tup", num(k), num(v)) }
	for _, c := range []struct {
		pairs []*ir.Expr
		want  string
	}{
		{nil, "Map()"},
		{[]*ir.Expr{pair(1, 5), pair(2, 5)}, "Map(1 -> 5, 2 -> 5)"},
		{[]*ir.Expr{pair(2, 5), pair(1, 5), pair(2, 5)}, "Map(1 -> 5, 2 -> 5)"},
		{[]*ir.Expr{pair(1, 5), pair(1, 3)}, "1"},
		{[]*ir.Expr{pair(1, 3), pair(1, 5)}, "1"},
		{[]*ir.Expr{pair(2, 3), pair(1, 3), pair(3, 1), pair(2, 4)}, "2"},
	} {
		for _, operator := range []string{"Map", "setToMap"} {
			e := app("Map", c.pairs...)
			if operator == "setToMap" {
				e = app("setToMap", app("Set", c.pairs...))
			}
			m, err := Compile(specOf(map[string]*ir.Expr{"m": e}), "m")
			if err != nil {
				t.Fatal(err)
			}
			got := ""
			if v, err := m.Worker(new(atomic.Bool)).Eval("m", nil); err != nil {
				got = err.Error()
			} else {
				got = v.String()
			}
			want := c.want
			if !strings.HasPrefix(want, "Map") {
				want = "[QNT501] Called '" + operator + "' with several values for the key " + want
			}
			if got != want {
				t.Errorf("%s: got %s, want %s", operator, got, want)
			}
		}
	}
}

// TestCellIsConstant checks that a cell does not keep a value that depends on the state.
func TestCellIsConstant(t *testing.T) {
	m, err := Compile(specOf(map[string]*ir.Expr{"a": ref("x")}), "a")
	if err != nil {
		t.Fatal(err)
	}
	w := m.Worker(new(atomic.Bool))
	w.cur = State{num1, num1}
	defer func() {
		if r := recover(); r == nil || !strings.Contains(fmt.Sprint(r), "depends on the state") {
			t.Errorf("got %v", r)
		}
	}()
	new(cell).get(w, nil, m.defs["a"].body.expr)
}

func TestListsUpTo(t *testing.T) {
	huge := value.Value(value.Int(1 << 40))
	if got := allListsUpTo(value.NewSet(), huge); got.String() != "Set([])" {
		t.Errorf("got %v", got)
	}
	defer func() {
		if e, ok := recover().(*value.Error); !ok || !strings.Contains(e.Error(), "too many") {
			t.Errorf("got %v", e)
		}
	}()
	allListsUpTo(value.NewSet(num1), huge)
}

// TestTotalOperators checks that no expression fails which goint takes for one that cannot. exists and forall stop early for these.
func TestTotalOperators(t *testing.T) {
	spec := read(t, "operators")
	failed := 0
	for _, d := range spec.Defs {
		if !strings.HasPrefix(d.Name, "c_") {
			continue
		}
		m, err := Compile(spec, d.Name)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := m.Worker(new(atomic.Bool)).Eval(d.Name, nil); err != nil {
			failed++
			// The first exception in the comment of total.
			if !m.defs[d.Name].body.partial && !strings.HasPrefix(d.Name, "c_huge_") {
				t.Errorf("%s: goint takes it for something that cannot fail, but %v", d.Name, err)
			}
		}
	}
	if failed < 40 {
		t.Errorf("only %d cases fail, so this proves little", failed)
	}
}

// TestExistsEvaluatesAll has cases in which an error after a hit counts. The backends of
// Quint differ there, so the conformance suite would accept both results.
func TestExistsEvaluatesAll(t *testing.T) {
	spec := read(t, "operators")
	for _, s := range settings {
		t.Run(s.name, func(t *testing.T) {
			configure(t, s.weight, s.maxInlined)
			for _, name := range []string{"get", "nth", "head", "assert", "call", "named", "passed", "strict2"} {
				name = "c_exists_" + name
				m, err := Compile(spec, name)
				if err != nil {
					t.Fatal(err)
				}
				if v, err := m.Worker(new(atomic.Bool)).Eval(name, nil); err == nil {
					t.Errorf("%s: got %v and no error", name, v)
				}
			}
		})
	}
}

// limited reports whether an error says that something is too large.
func limited(err error) bool {
	var e *value.Error
	return errors.As(err, &e) && e.Code == "QNT501"
}

// TestLimitsOperators evaluates the cases of the conformance suite with small limits. They may
// refuse a case, but not change its result.
func TestLimitsOperators(t *testing.T) {
	spec := read(t, "operators")
	refused, answered := 0, 0
	for _, d := range spec.Defs {
		if !strings.Contains(d.Name, "c_") {
			continue
		}
		m, err := Compile(spec, d.Name)
		if err != nil {
			t.Fatal(err)
		}
		v, wantErr := m.Worker(new(atomic.Bool)).Eval(d.Name, nil)
		want := fmt.Sprint(v, wantErr)
		for _, limits := range [][2]int{{1 << 24, 0}, {1, 0}, {2, 1}, {3, 0}, {4, 4}, {6, 2}, {10, 3}, {30, 10}} {
			undo := value.SetLimits(limits[0], limits[1])
			v, err := m.Worker(new(atomic.Bool)).Eval(d.Name, nil)
			undo()
			if limited(err) {
				refused++
			} else if answered++; fmt.Sprint(v, err) != want {
				t.Errorf("%s with the limits %v: %v (%v), want %s", d.Name, limits, v, err, want)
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
	two := func(op string, second *ir.Expr) *ir.Expr {
		l := lam("s", app(op, ref("s"), second))
		l.Params = append(l.Params, ir.Param{Name: "i"})
		return l
	}
	times := app("to", num(1), num(20))
	for name, e := range map[string]*ir.Expr{
		"concat": app("fold", times, app("List", num(1)), two("concat", ref("s"))),
		"append": app("fold", app("to", num(1), num(1500)), app("List"), two("append", ref("i"))),
		"union":  app("fold", times, app("Set"), two("union", app("to", app("imul", ref("i"), num(100)), app("imul", app("iadd", ref("i"), num(1)), num(100))))),
	} {
		m, err := Compile(specOf(map[string]*ir.Expr{"a": e}), "a")
		if err != nil {
			t.Fatal(err)
		}
		if v, err := m.Worker(new(atomic.Bool)).Eval("a", nil); !limited(err) {
			t.Errorf("%s: got %v (%v)", name, v, err)
		}
	}
}
