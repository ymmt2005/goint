// Package mbt tests Go code against a spec in the language Quint.
//
// A module of a spec gives a test one of two things:
//
//   - Cases: inputs with their answers, for code that decides something. The test asks the code for each of them. See [Cases].
//   - Histories: runs of the spec with the state after each step, for rules that hold across several steps. The test makes each step happen in the code, and
//     compares the code with the state. See [Histories].
//
// The test gets them straight from the spec with [Spec], or from a file that goint generate wrote with [File].
//
// https://ymmt2005.github.io/goint/data-files.html says what a module has to define, and how the values look.
//
// # Limitations
//
//   - The specs and files must be in the Go module of the test, by the text of their paths. This can refuse one that a symbolic link leads to, although go test would look at it.
//   - An embedded pointer to a struct stays nil if the data has nothing for it, and the test does not fail.
//   - A type that decodes or encodes itself is not checked for fields that got nothing. As the key of a map, it needs both methods, and they must fit together.
//   - A struct with the option omitzero is not checked for them if all its values are zero. A pointer to a struct is.
//   - The search for histories stops at 100 million states, or about 4 GB of memory, and the test fails. Set MaxStates of [Spec] to test with random runs then. goint generate has the flags --max-states and --max-memory. Read its file with [File].
//   - The option case:ignore of a field does not work. Give the field the name that the spec has.
package mbt

import (
	"cmp"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/ymmt2005/goint/internal/datafile"
	"github.com/ymmt2005/goint/internal/paths"
)

// Source is where a test gets its data from: a [File] or a [Spec].
type Source interface {
	// name is for messages.
	name() string
	// read returns the content of a data file.
	read(t testing.TB, histories bool) ([]byte, error)
}

// File is the path of a file that goint generate wrote. Use it for a spec that is not in the Go module of the test, or if the search of a [Spec] takes too long.
//
// The file itself must be in the Go module of the test, such as in testdata/quint of its package. go test does not notice a change of another file, and would show an old result from its cache.
//
// goint generate -check says whether the files are up to date. Run it in CI, since a test cannot know that.
type File string

func (f File) name() string { return string(f) }

func (f File) read(testing.TB, bool) ([]byte, error) {
	if err := inModule(string(f)); err != nil {
		return nil, fmt.Errorf("%w. Let goint generate write the file into the module", err)
	}
	// This is the path that inModule and go test look at. They take link/.. out of the text, and the system does not.
	return os.ReadFile(filepath.Clean(string(f)))
}

// Spec is a module of a spec. The test evaluates it, so there is nothing to generate. For histories, it visits every state that the module can reach, up to MaxStates.
//
// The spec and all that it imports must be in the Go module of the test. go test does not notice a change of another file, and would show an old result from its cache.
//
// A mistake in the form of a mutant in one of these files is an error, as for goint typecheck.
type Spec struct {
	// File is the path of a .qnt file.
	File string
	// Module is the name of a module in it. It can be empty if there is only one, or if it has the name of the file.
	Module string
	// MaxSteps is how many steps all histories of the module together can have. 0 stands for 100,000. If they need more, the test fails, and says how many, unless it is far more.
	//
	// If you set it, also to 100,000, the test runs with what fits. Then the log says what is missing, which go test shows with -v.
	// The test still fails if there is no room for each fact and each mutant once, or if the module has a variable kind, since that has no such limit.
	MaxSteps int
	// MaxStates is for a model that is too large to visit all of its states. If it has more, or needs too much memory, the histories are random runs, with 40,000 steps or MaxSteps in all.
	// What happens only in other runs is not tested, and the log of the test says so.
	//
	// 0 stands for the largest search that goint does, and the test fails if the model has more states. A small number, such as 1,000,000, saves the time of that search.
	MaxStates int
}

func (s Spec) name() string {
	if s.Module == "" {
		return s.File
	}
	return s.File + ", module " + s.Module
}

// The limits are the defaults of goint verify. The heap may grow while the collector runs, so its limit is lower than the 4 GB there.
var limits = datafile.Options{MaxStates: 100_000_000, MaxHeap: 2_800_000_000}

// turn makes tests that run at the same time evaluate their specs one after another. Each uses all cores, and the limit on the memory is for all of them together.
var turn sync.Mutex

func (s Spec) read(t testing.TB, histories bool) ([]byte, error) {
	o := limits
	o.File, o.Module, o.Histories = s.File, s.Module, histories
	o.MaxSteps = s.MaxSteps
	if s.MaxStates < 0 || s.MaxStates > 0 && !histories {
		return nil, fmt.Errorf("MaxStates is %d. It is a limit for histories, and must not be negative", s.MaxStates)
	}
	if s.MaxStates > 0 {
		o.MaxStates, o.Sample = s.MaxStates, true
	}
	o.Read = func(path string) ([]byte, error) {
		if err := inModule(path); err != nil {
			return nil, fmt.Errorf("%w. Let goint generate write a file into the module, and use mbt.File", err)
		}
		return os.ReadFile(path)
	}
	turn.Lock()
	d, err := datafile.Make(t.Context(), o)
	turn.Unlock()
	if l := (*datafile.LimitError)(nil); errors.As(err, &l) && l.CanSample {
		return nil, errors.New("the model is too large to choose from all of its steps. Make it smaller, or set MaxStates to 1000000 to test with random runs. What happens only in other runs is not tested then")
	}
	if err != nil {
		return nil, err
	}
	if len(d.Unchecked) > 0 {
		t.Logf("%s: not checked for these histories, since an import hides them or gives them a prefix: %s", s.name(), strings.Join(d.Unchecked, ", "))
	}
	for _, note := range d.Notes {
		t.Logf("%s: %s", s.name(), note)
	}
	return d.JSON, nil
}

// start is the directory in which go test starts a test, which is that of its package. The test can go elsewhere.
var start, _ = os.Getwd()

// inModule returns an error if a path is not in the Go module of the test.
func inModule(path string) error {
	root, err := paths.Above(start, "go.mod")
	if err != nil || root == "" {
		// Without a module, such as for a test that was compiled before, go test does not decide whether to run.
		return err
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return err
	}
	// go test follows links, too, in some cases. This is stricter, and so never accepts a file that go test does not look at.
	if in, err := filepath.Rel(root, abs); err != nil || !filepath.IsLocal(in) {
		return fmt.Errorf("%s is not in the Go module of the test, %s. go test would not notice a change of it, and show an old result", path, root)
	}
	return nil
}

// load returns the value of a key of the data. other is what the data has if it is not that.
func load(t testing.TB, s Source, key, other string) (jsontext.Value, error) {
	b, err := s.read(t, key == "histories")
	if err != nil {
		return nil, err
	}
	var file map[string]jsontext.Value
	if err := json.Unmarshal(b, &file); err != nil {
		return nil, fmt.Errorf("this is no file of goint generate: %w", err)
	}
	var version int
	if v, ok := file["version"]; !ok {
		return nil, errors.New("this is no file of goint generate, since it has no version")
	} else if err := json.Unmarshal(v, &version); err != nil {
		return nil, fmt.Errorf("the version: %w", err)
	}
	if version != datafile.Version {
		return nil, fmt.Errorf("the file has version %d of the format, and this version of goint knows only %d. Use the same version of goint for the file and the test", version, datafile.Version)
	}
	if _, ok := file["sample"]; ok {
		t.Logf("%s: the model is too large to choose from all of its steps. These histories are random runs, and what happens only in other runs is not tested", s.name())
	}
	_, isSpec := s.(Spec)
	// With a Spec, the log already says it.
	if text, ok := file["missing"]; ok && !isSpec {
		var missing struct {
			Pairs int `json:"pairs"`
			Of    int `json:"of"`
		}
		if err := json.Unmarshal(text, &missing); err != nil {
			return nil, fmt.Errorf("the key missing: %w", err)
		}
		t.Logf("%s: %d of the %d pairs of facts are missing in these histories, since they had no room for more steps", s.name(), missing.Pairs, missing.Of)
	}
	v, ok := file[key]
	if _, isOther := file[other]; !ok && isOther {
		return nil, fmt.Errorf("it has %s and no %s", other, key)
	}
	if !ok {
		return nil, fmt.Errorf("it has no %s", key)
	}
	return v, nil
}

// decode sets to to a value, and refuses a key that to has no field for.
func decode(v jsontext.Value, to any) error {
	return json.Unmarshal(v, to, json.RejectUnknownMembers(true))
}

// Cases returns the cases that a module defines as cases.
//
// T is the type for all of them, such as a slice of structs for a set of records. encoding/json/v2 decodes the values, so the tags of the fields and the methods of the types work as there.
//
// The test fails if a record has a field that its struct lacks, or the other way round. So it notices when the spec changes. A field with the option omitzero may be without a value, such as one
// for a variant that not every case has.
func Cases[T any](t testing.TB, s Source) T {
	t.Helper()
	var out T
	v, err := load(t, s, "cases", "histories")
	if err == nil {
		err = v.Compact()
	}
	if text := string(v); err == nil && (text == "[]" || text == "{}" || text == "null") {
		err = errors.New("it has no cases, so the test would test nothing")
	}
	if err == nil {
		err = decodeAll(v, &out)
	}
	if err != nil {
		t.Fatalf("%s: %v", s.name(), err)
	}
	return out
}

// History is a run of a spec.
type History[S any] struct {
	// States has the initial state, and then the state after each step.
	States []S
	// Steps has the step to each state, so Steps[n] leads from States[n-1] to States[n]. Steps[0] is empty. Steps is nil for a module with a variable kind.
	Steps []Step
	// changes has what each step changed, for messages.
	changes []string
}

// Step is what a step of a spec does.
type Step struct {
	// Action is the name of the action.
	Action string
	// Refused says why the code must refuse the step, with the reasons of //goint:refuses in the spec. Nothing changes then. It is empty if the code must do the step.
	Refused []string
	// with has its data, and answer that of Answer.
	with, answer jsontext.Value
}

// With sets a struct to the data of the step: the arguments of the action, and the choices that it makes with nondet. to is a pointer to it.
// First, it sets the whole struct to its zero value, so that nothing of another step stays.
//
// The struct needs a field for each of them, and no other one, as for [Cases].
func (s Step) With(to any) error {
	if p := reflect.ValueOf(to); p.Kind() == reflect.Pointer && !p.IsNil() {
		p.Elem().SetZero()
	}
	if err := decodeAll(s.with, to); err != nil {
		return fmt.Errorf("the data of the action %s: %w", s.Action, err)
	}
	return nil
}

// Answer sets a value to what the code must answer: the value of //goint:answer in the spec. to is a pointer to it. It is an error if the step has no answer, as if the code must refuse it.
//
// Like With, it first sets the value to its zero value, and a struct needs a field for each one of a record.
func (s Step) Answer(to any) error {
	if s.answer == nil {
		return fmt.Errorf("the action %s has no answer", s.Action)
	}
	if p := reflect.ValueOf(to); p.Kind() == reflect.Pointer && !p.IsNil() {
		p.Elem().SetZero()
	}
	if err := decodeAll(s.answer, to); err != nil {
		return fmt.Errorf("the answer of the action %s: %w", s.Action, err)
	}
	return nil
}

func (s Step) String() string {
	out := s.Action + " " + string(s.with)
	if len(s.Refused) > 0 {
		out += " (refused: " + strings.Join(s.Refused, ", ") + ")"
	}
	if s.answer != nil {
		out += " (answer: " + string(s.answer) + ")"
	}
	return out
}

// Histories returns the histories of a module. Together they have each pair of facts about a state and a step, wherever the spec allows it:
// https://ymmt2005.github.io/goint/choosing-histories.html. For a module with a variable kind, they have each value of that instead.
//
// If they need too many steps, some pairs are missing, and the log of the test says so, which go test shows with -v: https://ymmt2005.github.io/goint/choosing-histories.html#the-limit. With a [Spec], the test fails instead,
// unless the limit is set.
//
// For a module that is too large, they are random runs instead, and promise less: https://ymmt2005.github.io/goint/choosing-histories.html#if-the-model-is-too-large.
//
// The runs begin with the action init of the module and go on with step, or with historyInit and historyStep if it has those. They also have calls that the code must refuse, and what it must answer,
// if comments in the spec say so: https://ymmt2005.github.io/goint/histories.html.
//
// With a [Spec], the test fails if an invariant of the module is false in any state that goint visits, not only in the histories. An invariant that an import hides or gives a prefix, as in import design as d, is not
// checked. The log of the test names it, which go test shows with -v. goint check should check it, in a model of its own.
//
// S is the type of a state. It needs a field for each variable except kind, and must have no other field, as for [Cases]. An embedded struct can hold those that the code does not show.
// encoding/json/v2 decodes the values.
func Histories[S any](t testing.TB, s Source) []History[S] {
	t.Helper()
	out, err := histories[S](t, s)
	if err != nil {
		t.Fatalf("%s: %v", s.name(), err)
	}
	return out
}

func histories[S any](t testing.TB, s Source) ([]History[S], error) {
	v, err := load(t, s, "histories", "cases")
	if err != nil {
		return nil, err
	}
	var runs [][]map[string]jsontext.Value
	if err := json.Unmarshal(v, &runs); err != nil {
		return nil, err
	}
	if len(runs) == 0 {
		return nil, errors.New("it has no histories, so the test would test nothing")
	}
	out := make([]History[S], len(runs))
	for i, run := range runs {
		if len(run) == 0 {
			return nil, fmt.Errorf("history %d has no state, so the test would test nothing", i)
		}
		state := map[string]jsontext.Value{}
		// A variable can have this name only in a module with a variable kind, and then the first state has it, too.
		_, isVariable := run[0][stepKey]
		for n, changed := range run {
			var step Step
			if text, ok := changed[stepKey]; ok && !isVariable {
				var err error
				if step, err = readStep(text); err != nil {
					return nil, fmt.Errorf("history %d, state %d: the step: %w", i, n, err)
				}
				delete(changed, stepKey)
				if n == 1 {
					out[i].Steps = append(out[i].Steps, Step{})
				}
			}
			if n > 0 && (step.Action != "") != (out[i].Steps != nil) {
				return nil, fmt.Errorf("history %d, state %d: only some of the states have a step", i, n)
			}
			if step.Action != "" {
				out[i].Steps = append(out[i].Steps, step)
			}
			maps.Copy(state, changed)
			b, err := json.Marshal(state)
			if err != nil {
				return nil, err
			}
			var to S
			if err := decodeAll(b, &to); err != nil {
				return nil, fmt.Errorf("history %d, state %d: %w", i, n, err)
			}
			out[i].States = append(out[i].States, to)
			var parts []string
			for _, name := range slices.Sorted(maps.Keys(changed)) {
				parts = append(parts, name+" = "+string(changed[name]))
			}
			text := cmp.Or(strings.Join(parts, ", "), "nothing")
			if step.Action != "" {
				text = step.String() + ": " + text
			}
			out[i].changes = append(out[i].changes, text)
		}
	}
	return out, nil
}

// stepKey is the key of a step.
const stepKey = "step"

func readStep(text jsontext.Value) (Step, error) {
	var in struct {
		Action  string         `json:"action"`
		With    jsontext.Value `json:"with"`
		Refused []string       `json:"refused"`
		Answer  jsontext.Value `json:"answer"`
	}
	if err := decode(text, &in); err != nil {
		return Step{}, err
	}
	if in.Action == "" || in.With.Kind() != '{' {
		return Step{}, fmt.Errorf("%s has no action or no object with its data", text)
	}
	return Step{in.Action, in.Refused, in.With, in.Answer}, nil
}

// Replay makes each step of the history happen in the code, and compares the code with the state after it.
//
// It first calls compare with the initial state. Then it calls take for each step, and compare with the state after that. take(n) makes the step from States[n-1] to States[n] happen.
//
// If one of them returns an error, Replay ends the test, and shows the last steps of the spec with what each changed. It does the same if one of them lets the test fail, as with t.Error, but
// it cannot notice that if the test has failed before. So an error is better.
func (h History[S]) Replay(t testing.TB, take func(n int) error, compare func(want S) error) {
	t.Helper()
	n, ended := 0, false
	defer func() {
		// The test can also end inside of take or compare, as with t.Fatal.
		if !ended {
			t.Logf("this was at state %d. %s", n, h.upTo(n))
		}
	}()
	failed := t.Failed()
	for ; n < len(h.States); n++ {
		var err error
		if n > 0 {
			err = take(n)
		}
		if err == nil && t.Failed() == failed {
			err = compare(h.States[n])
		}
		if err == nil && t.Failed() == failed {
			continue
		}
		if err == nil {
			err = errors.New("the test failed here")
		}
		ended = true
		t.Fatalf("state %d: %v\n%s", n, err, h.upTo(n))
	}
	ended = true
}

// upTo returns the last changes before and at a state.
func (h History[S]) upTo(n int) string {
	const shown = 10
	var b strings.Builder
	b.WriteString("The spec up to there, with what each step changed:")
	for i := max(0, n-shown); i <= n; i++ {
		fmt.Fprintf(&b, "\n  %d: %s", i, h.changes[i])
	}
	return b.String()
}
