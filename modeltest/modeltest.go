// Package modeltest is a throwaway for the experiment with models in Go, see docs/gointml.md. It is not what goint would have.
//
// It visits the states of a model as compiled Go, and helps tests that call a model themselves. It does not choose its runs as goint does, and ignores mutants.
package modeltest

import (
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/spec"
)

// In a model with more states, the runs are random.
const maxStates, randomRuns, randomSteps = 50_000, 500, 100

// A Model is a pointer to the state. It also has Init, with a setting if the model has Settings.
type Model interface{ Step() }

// Check looks at the invariants, the observations, and the properties of steps and in the end of the model in a directory, in each of its Settings. If there are too many states, it only looks at the first ones, and not at what some state or a run without an end must have.
func Check[M Model](t *testing.T, dir string) {
	if !prepared(t, dir) {
		return
	}
	var names []string
	for _, k := range reflect.ValueOf(spec.Settings).MapKeys() {
		names = append(names, k.String())
	}
	slices.Sort(names)
	for _, name := range names {
		t.Run(cmp.Or(name, "no setting"), func(t *testing.T) {
			x := explore[M](t, name)
			typ := reflect.TypeFor[M]()
			for i := range typ.NumMethod() {
				m, seen := typ.Method(i), false
				if m.Type.NumIn() == 2 && m.Type.In(1) == typ && m.Type.NumOut() == 1 {
					if wrong := x.checkSteps(m); wrong != "" {
						t.Error(wrong)
					}
					continue
				}
				if m.Type.NumIn() == 1 && m.Type.NumOut() == 1 && m.Type.Out(0) == reflect.TypeFor[spec.Temporal]() {
					if x.complete() {
						if wrong := x.checkTemporal(m); wrong != "" {
							t.Error(wrong)
						}
					}
					continue
				}
				if m.Type.NumIn() != 1 || m.Name == "Init" || m.Name == "Step" || slices.Contains(spec.Actions, m.Name) {
					continue
				}
				invariant := m.Type.NumOut() == 1 && m.Type.Out(0).Kind() == reflect.Bool
				if !invariant && m.Type.NumOut() > 0 {
					continue
				}
				for _, s := range x.states {
					var out []reflect.Value
					seen = spec.Observes(func() { out = m.Func.Call([]reflect.Value{reflect.ValueOf(copyOf(s))}) }) || seen
					if invariant && !out[0].Bool() {
						t.Errorf("%s is false in %+v", m.Name, reflect.ValueOf(s).Elem())
						break
					}
				}
				if !invariant && !seen && x.complete() {
					t.Errorf("no state has %s", m.Name)
				}
			}
			t.Logf("%d states, and these are all: %v", len(x.states), x.complete())
		})
	}
}

// Refuses is for a test that calls the actions of a model itself. It wants the model to refuse a call of an action. After a refusal, s is as it was before.
func Refuses[S any, M interface {
	*S
	Model
}](t *testing.T, s M, call func()) {
	t.Helper()
	before := *s
	if !refused(call) {
		t.Error("the model allows this call")
		return
	}
	*s = before
}

func refused(call func()) (yes bool) {
	defer func() {
		switch r := recover(); r {
		case nil: // The call has returned, or has ended the test.
		case spec.Refused:
			yes = true
		default:
			panic(r)
		}
	}()
	call()
	return false
}

// Run tests real code against the model in a directory, in one of its Settings. start makes new real code for each run.
//
// For each action that Step calls, R has a method with the same name, the same parameters and the same results, and an error at the end, which says that the code refuses the call.
//
// Init and the actions must not choose, since real code would have to choose the same.
func Run[M Model, R interface{ Same(M) error }](t *testing.T, dir, setting string, start func(t *testing.T) R) {
	Runs(t, dir, setting, func(t *testing.T, steps []Step[M]) { Replay(t, steps, start(t)) })
}

// Step is a call of an action in a run, with the answers of the model, which are the results of the action, and the state after it. The first one of a run has no call, and the state after Init.
type Step[M Model] struct {
	Action  string
	Args    []any
	Refused bool
	Answers []any
	State   M
}

// Replay makes the calls of a run in real code, as Run describes it.
func Replay[M Model, R interface{ Same(M) error }](t *testing.T, steps []Step[M], real R) {
	if err := real.Same(steps[0].State); err != nil {
		t.Fatal(err)
	}
	for i, s := range steps[1:] {
		out := spec.CallWith(reflect.ValueOf(real).MethodByName(s.Action), s.Args)
		if n := len(out); n == 0 || out[n-1].Type() != reflect.TypeFor[error]() {
			t.Fatalf("%s of the real code must return an error at the end", s.Action)
		}
		if err, _ := out[len(out)-1].Interface().(error); (err != nil) != s.Refused {
			t.Fatalf("step %d, %s%+v: the code says %v, and must refuse it: %v", i+1, s.Action, s.Args, err, s.Refused)
		}
		var answers []any
		for _, a := range out[:len(out)-1] {
			answers = append(answers, a.Interface())
		}
		if !s.Refused && !slices.Equal(answers, s.Answers) {
			t.Fatalf("step %d, %s%+v: the answer is %s, want %s", i+1, s.Action, s.Args, show(answers), show(s.Answers))
		}
		if err := real.Same(s.State); err != nil {
			t.Fatalf("step %d, %s%+v: %v", i+1, s.Action, s.Args, err)
		}
	}
}

// show also has the type of each answer, which is the case of an interface.
func show(answers []any) string {
	var all []string
	for _, a := range answers {
		all = append(all, fmt.Sprintf("%T %+v", a, a))
	}
	return "(" + strings.Join(all, ", ") + ")"
}

// Runs is like Run for a test that needs a whole run at once, such as one that sets timers or has to be in a bubble of testing/synctest.
func Runs[M Model](t *testing.T, dir, setting string, test func(t *testing.T, steps []Step[M])) {
	if !prepared(t, dir) {
		return
	}
	x := explore[M](t, setting)
	total, runs := 0, 0
	run := func(run []step) {
		if x.chooses != "" {
			t.Fatalf("%s chooses, so the model is not for a test", x.chooses)
		}
		total, runs = total+len(run), runs+1
		steps := []Step[M]{{State: x.states[0]}}
		for _, st := range run {
			steps = append(steps, Step[M]{st.call.Name, st.call.Args, st.call.Refused, st.call.Answers, x.states[st.to]})
		}
		t.Run(fmt.Sprint(runs), func(t *testing.T) {
			t.Parallel()
			test(t, steps)
		})
	}

	if !x.complete() {
		r := rand.New(rand.NewPCG(1, 2))
		for range randomRuns {
			var path []step
			for at := 0; len(path) < randomSteps && len(x.steps(at)) > 0; at = path[len(path)-1].to {
				path = append(path, x.steps(at)[r.IntN(len(x.steps(at)))])
			}
			run(path)
		}
		t.Logf("more than %d states: %d random runs with %d steps", maxStates, runs, total)
		return
	}
	// Each call in each state, in as few runs as is easy.
	done := make([]int, len(x.states)) // how many steps of a state are in a run
	for at := range x.states {
		for done[at] < len(x.next[at]) {
			path := x.path(at)
			for here := at; done[here] < len(x.next[here]); {
				st := x.next[here][done[here]]
				done[here]++
				path, here = append(path, st), st.to
			}
			run(path)
		}
	}
	t.Logf("%d states: every call in every state, %d runs with %d steps", len(x.states), runs, total)
}

// step is a call of an action, from one state to another. They are the same if the action refuses the call.
type step struct {
	call     *spec.Call
	from, to int
}

type explorer[M Model] struct {
	t *testing.T
	// A state is a value, so == and the keys of a map of Go compare its contents.
	states []M
	index  map[any]int
	first  []step // how each state came up first. This is empty for an initial one.
	next   map[int][]step
	// changes has the steps from a state to others, with their marks.
	changes map[int][]change
	// chooses has the name of a function with several ends for the same call, or is empty.
	chooses string
}

// callKey is a call as a value, so == also compares the types of arguments that are interfaces.
type callKey struct {
	name string
	args spec.List[any]
}

func explore[M Model](t *testing.T, setting string) *explorer[M] {
	c := reflect.ValueOf(spec.Settings).MapIndex(reflect.ValueOf(setting))
	if !c.IsValid() {
		t.Fatalf("the model has no setting %q", setting)
	}
	x := &explorer[M]{t: t, index: map[any]int{}, next: map[int][]step{}, changes: map[int][]change{}}
	var s M
	spec.Ways(func() {
		s = reflect.New(reflect.TypeFor[M]().Elem()).Interface().(M)
		if init := reflect.ValueOf(s).MethodByName("Init"); init.Type().NumIn() == 0 {
			init.Call(nil)
		} else {
			init.Call([]reflect.Value{c})
		}
	}, func(_ *spec.Call, possible bool) {
		if possible {
			x.add(s, step{})
		}
	})
	if len(x.states) == 0 {
		t.Fatal("Init leads to no state")
	}
	if len(x.states) > 1 {
		x.chooses = "Init"
	}
	for i := 0; i < len(x.states) && x.complete(); i++ {
		x.steps(i)
	}
	return x
}

func (x *explorer[M]) complete() bool { return len(x.states) <= maxStates }

func (x *explorer[M]) add(s M, st step) int {
	k := reflect.ValueOf(s).Elem().Interface()
	i, ok := x.index[k]
	if !ok {
		i = len(x.states)
		x.index[k], x.states, x.first = i, append(x.states, s), append(x.first, st)
	}
	return i
}

func (x *explorer[M]) steps(from int) []step {
	if n, ok := x.next[from]; ok {
		return n
	}
	var s M
	seen, out := map[callKey]step{}, []step{}
	spec.Ways(func() {
		s = copyOf(x.states[from])
		s.Step()
	}, func(c *spec.Call, possible bool) {
		if c == nil && possible {
			x.t.Fatal("Step has a way without a call of an action")
		}
		if c == nil {
			return
		}
		st := step{c, from, from}
		if possible {
			st.to = x.add(s, st)
			if st.to != from {
				x.changes[from] = append(x.changes[from], change{st.to, spec.Marks()})
			}
		}
		k := callKey{c.Name, spec.ListOf(c.Args...)}
		if before, ok := seen[k]; ok {
			if before.to != st.to || before.call.Refused != c.Refused || !slices.Equal(before.call.Answers, c.Answers) {
				x.chooses = c.Name
			}
			return
		}
		seen[k] = st
		out = append(out, st)
	})
	x.next[from] = out
	return out
}

func copyOf[M Model](s M) M {
	p := reflect.New(reflect.TypeFor[M]().Elem())
	p.Elem().Set(reflect.ValueOf(s).Elem())
	return p.Interface().(M)
}

// path has the steps from the initial state to another one.
func (x *explorer[M]) path(to int) (path []step) {
	for ; to > 0; to = x.first[to].from {
		st := x.first[to]
		st.to = to
		path = append(path, st)
	}
	slices.Reverse(path)
	return path
}

// prepared says whether spec knows the settings of the model and the calls of its actions. Compiled Go does not tell them.
// If not, it changes a copy of the source, and runs the same test again with it.
func prepared(t *testing.T, dir string) bool {
	t.Helper()
	if spec.Settings != nil {
		return true
	}
	const again = "GOINT_MODELTEST"
	if os.Getenv(again) != "" {
		t.Fatalf("%s has no model", dir)
	}
	files, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		t.Fatal(err)
	}
	tmp, replace, last, settings := t.TempDir(), map[string]string{}, "", `map[string]bool{"": true}`
	var actions []string
	for i, f := range files {
		if strings.HasSuffix(f, "_test.go") {
			continue
		}
		text, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		text, has, called, err := mark(f, text)
		if err != nil {
			t.Fatal(err)
		}
		f, err = filepath.Abs(f)
		if err != nil {
			t.Fatal(err)
		}
		if has {
			settings = "Settings"
		}
		replace[f] = filepath.Join(tmp, fmt.Sprint(i, ".go"))
		if err := os.WriteFile(replace[f], text, 0o600); err != nil {
			t.Fatal(err)
		}
		actions = append(actions, called...)
		if bytes.Contains(text, []byte("spec.Do(")) {
			last = replace[f]
		}
	}
	if last == "" {
		t.Fatalf("%s has no Step that calls an action", dir)
	}
	text, err := os.ReadFile(last)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(last, fmt.Appendf(text, "\nfunc init() { spec.Settings, spec.Actions = %s, %#v }\n", settings, actions), 0o600); err != nil {
		t.Fatal(err)
	}
	overlay, err := json.Marshal(map[string]any{"Replace": replace})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "overlay.json"), overlay, 0o600); err != nil {
		t.Fatal(err)
	}
	name := "^" + strings.ReplaceAll(regexp.QuoteMeta(t.Name()), "/", "$/^") + "$"
	args := []string{"test", "-v", "-count=1", "-failfast", "-overlay=" + filepath.Join(tmp, "overlay.json"), "-run=" + name}
	if info, ok := debug.ReadBuildInfo(); ok {
		for _, s := range info.Settings {
			if s.Key == "-race" || s.Key == "-tags" {
				args = append(args, s.Key+"="+s.Value)
			}
		}
	}
	cmd := exec.CommandContext(t.Context(), "go", append(args, ".")...)
	cmd.Env = append(os.Environ(), again+"=1")
	out, err := cmd.CombinedOutput()
	// The runs have numbers, and each that passes has a line of its own.
	out = regexp.MustCompile(`(?m)^(=== .*| +--- PASS: .*/\d+ .*)\n`).ReplaceAll(out, nil)
	out = out[:min(len(out), 10_000)]
	if err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	if bytes.Contains(out, []byte("no tests to run")) {
		t.Fatalf("go test does not find this test again:\n%s", out)
	}
	t.Logf("\n%s", out)
	return false
}

// mark changes each call s.Action(x) in Step to spec.Do("Action", s.Action, x), also if it is a way s.Action of an Any. It says whether the file has the Settings, and which methods of the state are called as statements, or are ways of an Any, so they are actions.
func mark(name string, text []byte) (marked []byte, settings bool, actions []string, err error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, text, parser.SkipObjectResolution)
	if err != nil {
		return nil, false, nil, err
	}
	type edit struct {
		from, to int
		text     string
	}
	var edits []edit
	offset := func(p token.Pos) int { return fset.Position(p).Offset }
	for _, d := range file.Decls {
		f, ok := d.(*ast.FuncDecl)
		if !ok || f.Recv == nil || len(f.Recv.List[0].Names) == 0 {
			continue
		}
		for n := range ast.Preorder(f.Body) {
			st, ok := n.(*ast.ExprStmt)
			if !ok {
				continue
			}
			call, ok := st.X.(*ast.CallExpr)
			if !ok {
				continue
			}
			action, ok := call.Fun.(*ast.SelectorExpr)
			if !ok {
				continue
			}
			self := func(e ast.Expr) bool { x, ok := e.(*ast.Ident); return ok && x.Name == f.Recv.List[0].Names[0].Name }
			for _, a := range call.Args {
				if way, ok := a.(*ast.SelectorExpr); ok && self(way.X) && action.Sel.Name == "Any" {
					actions = append(actions, way.Sel.Name)
					if f.Name.Name == "Step" {
						from, to := offset(way.Pos()), offset(way.End())
						edits = append(edits, edit{from, to, fmt.Sprintf("func() { spec.Do(%q, %s) }", way.Sel.Name, text[from:to])})
					}
				}
			}
			if !self(action.X) {
				continue
			}
			actions = append(actions, action.Sel.Name)
			if f.Name.Name != "Step" {
				continue
			}
			from, to := offset(call.Pos()), offset(call.Lparen)
			edits = append(edits, edit{from, to + 1, fmt.Sprintf("spec.Do(%q, %s, ", action.Sel.Name, text[from:to])})
		}
	}
	slices.SortFunc(edits, func(a, b edit) int { return a.from - b.from })
	at := 0
	for _, e := range edits {
		marked = append(append(marked, text[at:e.from]...), e.text...)
		at = e.to
	}
	return append(marked, text[at:]...), slices.ContainsFunc(file.Decls, func(d ast.Decl) bool {
		g, ok := d.(*ast.GenDecl)
		return ok && g.Tok == token.VAR
	}), actions, nil
}
