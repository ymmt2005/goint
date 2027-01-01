// Package datafile makes the data that a spec gives to tests: cases and histories, as JSON.
//
// manual/src/data-files.md describes the format. Its readers can be in any language, and package mbt is one.
package datafile

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"slices"
	"strings"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/report"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/value"
)

// Version is that of the format. It goes up with a change that a reader could misread, and not with a new key beside "version".
const Version = 1

// The names that a module gives its data by.
const (
	casesName = "cases"
	initName  = "historyInit"
	stepName  = "historyStep"
	kindName  = "kind"
	// stepKey is the key of a step in the histories.
	stepKey = "step"
)

// Options says where the data comes from.
type Options struct {
	// File has the module Module. If that is empty, it is the only one in the file, or the one with the name of the file.
	File, Module string
	// Histories asks for histories in place of cases.
	Histories bool
	// Read is how to read a file.
	Read func(path string) ([]byte, error)
	// MaxStates is a limit for the search of the histories, and MaxHeap also for the text of the data. See check.Options.
	MaxStates int
	MaxHeap   uint64
	// Sample allows histories from random runs if the model has more states than fit into the limits, or if the choice of the histories needs too much memory. Otherwise, that is a LimitError. SharedHeap says that Make gets called again after one at MaxHeap, so that is still a LimitError.
	Sample, SharedHeap bool
	// MaxSteps is how many steps all histories together can have, for a module without a variable kind. If not all pairs of facts fit, Data.Notes says so.
	// 0 stands for defaultMaxSteps, and then it is an error instead, or a warning with Partial. It is always an error if not even each fact and each mutant fits.
	//
	// Random runs fill it, and 0 stands for defaultSampleSteps.
	MaxSteps int
	// Partial allows histories without all pairs of facts if MaxSteps is 0. Then Data.Warning says so.
	Partial bool
	// MaxStepsKey is how messages call MaxSteps. It is MaxSteps if it is empty.
	MaxStepsKey string

	// init and step are the actions of the histories.
	init, step string
}

// Data is what a module gives.
type Data struct {
	// JSON is the content of the file.
	JSON []byte
	// Summary says how much it is.
	Summary string
	// Unchecked are the invariants that nobody has checked for the histories, since an import hides them or gives them a prefix.
	Unchecked []string
	// Notes are sentences about what the histories cannot show.
	Notes []string
	// Warning is not empty if the histories promise less than others, and the user has not said that this is fine: they are random runs, or do not have all pairs of facts. It can have several lines.
	// Limit is why goint did not choose from all steps, or NoLimit.
	Warning string
	Limit   check.Limit
}

// LimitError says that goint stopped at a limit.
type LimitError struct {
	Limit check.Limit
	// CanSample says that Sample would help, since histories from random runs could take the place of the others.
	CanSample bool
}

func (e *LimitError) Error() string {
	if e.Limit == check.HeapLimit {
		return "goint stopped at the limit on the memory, so there is no data"
	}
	return "goint stopped at the limit on the number of states, so there is no data"
}

// Make returns the data of a module. The text of an error can have several lines, such as the way to a state in which an invariant is false.
func Make(ctx context.Context, o Options) (*Data, error) {
	if o.MaxSteps < 0 || o.MaxSteps > 0 && !o.Histories {
		return nil, fmt.Errorf("%s is %d. It is a limit for histories, and greater than 0", cmp.Or(o.MaxStepsKey, "MaxSteps"), o.MaxSteps)
	}
	p, err := resolve.LoadWith(o.File, o.Read)
	if err != nil {
		return nil, err
	}
	mutants, err := mutant.ReadAll(p)
	if err != nil {
		return nil, err
	}
	if o.Histories && mutant.Marked(p) {
		if p, err = resolve.LoadWith(o.File, mutant.WithMarks(o.Read, nil)); err != nil {
			return nil, err
		}
	}
	m, err := p.Main(o.Module)
	if err != nil {
		return nil, err
	}
	if o.Histories {
		return histories(ctx, p, m, mutants, o)
	}
	return cases(ctx, p, m, o)
}

// define checks that a module has a definition with a name, and with one of some qualifiers.
func define(m *resolve.Module, name string, qualifiers ...string) error {
	for _, o := range m.Operators() {
		if o.Name != name {
			continue
		}
		if !slices.Contains(qualifiers, o.Decl.Qualifier) {
			return fmt.Errorf("%v: %s is defined with %s, and needs %s", o.Decl.Pos, name, resolve.Qualifier(o.Decl.Qualifier), resolve.Qualifier(qualifiers[0]))
		}
		return nil
	}
	return fmt.Errorf("the module %s has no definition %s %s", m.Name, resolve.Qualifier(qualifiers[0]), name)
}

func cases(ctx context.Context, p *resolve.Program, m *resolve.Module, o Options) (*Data, error) {
	if err := define(m, casesName, "pureval", "val"); err != nil {
		return nil, err
	}
	program, err := compile.Value(p, m, casesName)
	if err != nil {
		return nil, err
	}
	v, err := check.Value(ctx, program)
	if err != nil {
		var b strings.Builder
		report.Failure(&b, report.NewNames(program), err, casesName)
		return nil, plain(ctx, err, strings.TrimPrefix(b.String(), "[failure] "))
	}
	var n int
	var empty string
	w, end := newWriter(ctx, o)
	defer end()
	text, err := w.file(casesName, casesName, func() {
		if n, empty = count(casesName, v); empty == "" {
			w.lines(v)
		}
	})
	if err != nil {
		return nil, err
	}
	if empty != "" {
		return nil, fmt.Errorf("the module %s has no cases: %s is empty, so a test would test nothing", m.Name, empty)
	}
	return &Data{JSON: text, Summary: report.Count(n, "case")}, nil
}

// table returns the cases of a table, which is a set, a list or a map. Those of a map are its keys. manual/src/data-files.md has this rule.
func table(v value.Value) (cases []value.Value, ok bool) {
	switch v := v.(type) {
	case *value.List:
		return v.Elems(), true
	case value.Set:
		return v.Finite().Elems(), true
	case *value.Map:
		return v.Keys().Elems(), true
	}
	return nil, false
}

// parts returns what a value that is no table is made of, with the names: the fields of a record, the elements of a tuple, or the value of a variant. It can have tables in it.
func parts(v value.Value) (names []string, vs []value.Value) {
	switch v := v.(type) {
	case *value.Record:
		for _, name := range v.Shape().Names() {
			names, vs = append(names, name), append(vs, v.Field(name))
		}
	case *value.Tuple:
		for i, e := range v.Elems() {
			names, vs = append(names, fmt.Sprintf("_%d", i+1)), append(vs, e)
		}
	case *value.Variant:
		if !value.Equal(v.Value(), value.Unit) {
			return []string{v.Tag()}, []value.Value{v.Value()}
		}
	}
	return names, vs
}

// count returns how many cases there are in the tables of a value, or 1 if it has no table. empty is the path of a table without a case.
func count(at string, v value.Value) (n int, empty string) {
	tables := false
	var add func(at string, v value.Value)
	add = func(at string, v value.Value) {
		if cases, ok := table(v); ok {
			tables = true
			n += len(cases)
			if len(cases) == 0 && empty == "" {
				empty = at
			}
			return
		}
		names, vs := parts(v)
		for i, v := range vs {
			add(at+"."+names[i], v)
		}
	}
	add(at, v)
	if !tables {
		n = 1
	}
	return n, empty
}

// file writes the whole file: the version, and what write writes with a key.
func (w *writer) file(key, what string, write func()) ([]byte, error) {
	return w.text(what, func() {
		w.put(fmt.Sprintf(`{"version": %d, `, Version))
		if w.sample > 0 {
			w.put(fmt.Sprintf(`"sample": {"from": %d}, `, w.sample))
		}
		if w.lack != nil {
			w.put(fmt.Sprintf(`"missing": {"pairs": %d, "of": %d}, `, w.lack.Missing, w.lack.Pairs))
		}
		w.key(0, key)
		write()
		w.put("}\n")
	})
}

// newWriter returns a writer that keeps to the limits. end ends that.
func newWriter(ctx context.Context, o Options) (w *writer, end func()) {
	var heavy atomic.Bool
	end = func() {}
	if o.MaxHeap > 0 {
		end = check.WatchHeap(o.MaxHeap, &heavy)
	}
	return &writer{
		stop: func() error {
			if heavy.Load() {
				return &LimitError{Limit: check.HeapLimit}
			}
			return ctx.Err()
		},
		// At the end, the text is there twice. MaxHeap is well below the limit of the user, which leaves room for so much.
		most: o.MaxHeap / 3,
	}, end
}

// plain returns an error with the text of a report, or without it if the context has ended.
func plain(ctx context.Context, err error, text string) error {
	if ctx.Err() != nil {
		return ctx.Err()
	}
	if text == "" {
		return err
	}
	return errors.New(strings.TrimSpace(text))
}

func histories(ctx context.Context, p *resolve.Program, m *resolve.Module, mutants []*mutant.Mutant, o Options) (*Data, error) {
	o.MaxStepsKey = cmp.Or(o.MaxStepsKey, "MaxSteps")
	o.init, o.step = initName, stepName
	if has := func(name string) bool {
		return slices.ContainsFunc(m.Operators(), func(d resolve.Operator) bool { return d.Name == name })
	}; !has(initName) && !has(stepName) {
		o.init, o.step = "init", "step"
	}
	for _, name := range []string{o.init, o.step} {
		if err := define(m, name, "action"); err != nil {
			return nil, err
		}
	}
	var invariants []string
	known, hidden := p.Properties(m, "invariant")
	for _, i := range known {
		invariants = append(invariants, i.Name)
	}
	var unchecked []string
	for _, i := range hidden {
		unchecked = append(unchecked, i.Name)
	}
	program, err := compile.Module(p, m, []string{o.init, o.step}, invariants)
	if err != nil {
		return nil, err
	}
	names := make([]string, len(program.Vars))
	for i, v := range program.Vars {
		names[i] = exec.Declared(v.Name)
		if j := slices.Index(names[:i], names[i]); j >= 0 {
			return nil, fmt.Errorf("the variables %s and %s would have the same name %s in the histories", program.Vars[j].Name, v.Name, names[i])
		}
	}
	kind := slices.Index(names, kindName)
	if kind < 0 && slices.Contains(names, stepKey) {
		return nil, fmt.Errorf("the module %s has a variable %s, and the histories need this name for what each step does", m.Name, stepKey)
	}

	calls := o.step
	if kind >= 0 {
		if calls = ""; o.MaxSteps != 0 {
			return nil, fmt.Errorf("%s does nothing here, since the module %s has a variable %s. Then the histories have each value of that, and no limit", o.MaxStepsKey, m.Name, kindName)
		}
	}
	marks := marksOf(program)
	if kind >= 0 && (marks.refuses || marks.answers) {
		return nil, fmt.Errorf("goint would not look at //goint:refuses and //goint:answer, since the module %s has a variable %s. Delete the variable", m.Name, kindName)
	}
	conditions := make([]int, len(invariants))
	for i := range conditions {
		conditions[i] = 2 + i
	}
	short := report.NewNames(program)
	property := func(condition int) string { return invariants[condition-2] }
	mistake := func(err error) error {
		var b strings.Builder
		if e := (*check.SpecError)(nil); errors.As(err, &e) {
			report.Mistake(&b, short, e, property)
		}
		return plain(ctx, err, b.String())
	}
	violation := func(condition int, t *check.Trace) error {
		var b strings.Builder
		report.Trace(&b, short, t)
		fmt.Fprintf(&b, "[violation] %s: false after %s, so there are no histories", property(condition), report.Count(len(t.States)-1, "step"))
		return plain(ctx, nil, b.String())
	}
	r, g, err := check.Visit(ctx, program, check.Options{Invariants: conditions, MaxStates: o.MaxStates, MaxHeap: o.MaxHeap, Calls: calls})
	if err != nil {
		return nil, mistake(err)
	}
	if g == nil {
		for _, c := range conditions {
			if t := r.Violated[c]; t != nil {
				return nil, violation(c, t)
			}
		}
		// Without all initial states, goint does not know whether there is only one to start from.
		able := kind < 0 && r.Initial > 0
		if !o.Sample || !able || o.SharedHeap && r.Limit == check.HeapLimit {
			return nil, &LimitError{r.Limit, able && !o.Sample}
		}
	}
	if r.Initial != 1 {
		return nil, fmt.Errorf("%s allows %d states, and a history needs one to start from", o.init, r.Initial)
	}
	if g != nil {
		d, err := fromGraph(ctx, p, m, program, mutants, o, g, names, kind)
		if l := (*LimitError)(nil); errors.As(err, &l) {
			if !o.Sample || kind >= 0 || o.SharedHeap {
				return nil, &LimitError{l.Limit, kind < 0 && !o.Sample}
			}
			// The search had room, but the choice has not. Without the graph, there is room again.
			g = nil
		} else if err != nil {
			return nil, err
		} else {
			d.Unchecked = unchecked
			d.Notes = append(d.Notes, marks.notes(g.Idle)...)
			return d, nil
		}
	}
	limit := r.Limit
	if r.Complete {
		limit = check.HeapLimit
	}
	d, err := sampled(ctx, p, m, program, conditions, mutants, o, names, marks)
	if v := (*violated)(nil); errors.As(err, &v) {
		return nil, violation(v.invariant, v.trace)
	}
	if err != nil {
		return nil, mistake(err)
	}
	d.Unchecked, d.Limit = unchecked, limit
	return d, nil
}

// fromGraph chooses the histories from all states. kind is the variable with this name, or -1.
func fromGraph(ctx context.Context, p *resolve.Program, m *resolve.Module, program *core.Program, mutants []*mutant.Mutant, o Options, g *check.Graph, names []string, kind int) (*Data, error) {
	// The search has ended, and long histories can still need much time and memory.
	w, end := newWriter(ctx, o)
	defer end()
	var runs []run
	var has, warning string
	var notes []string
	if kind >= 0 {
		chosen, kinds, err := choose(w.stop, g, kind)
		if err != nil {
			return nil, err
		}
		if len(chosen) == 0 {
			return nil, fmt.Errorf("the module %s has no histories: no step leads to another %s, so a test would test nothing", m.Name, kindName)
		}
		for _, states := range chosen {
			runs = append(runs, run{states: states})
		}
		has = report.Count(kinds, "kind") + " of steps"
	} else {
		var chosen *picked
		var err error
		if runs, chosen, notes, err = byPairs(p, m, program.Vars, mutants, o, w.stop, g, names); err != nil {
			return nil, err
		}
		has, w.lack = report.Count(chosen.steps, "step"), chosen.lack
		switch {
		case w.lack == nil:
		case o.MaxSteps > 0:
			notes = slices.Insert(notes, 0, w.lack.accepted())
		case o.Partial:
			warning = w.lack.Error()
		default:
			return nil, w.lack
		}
	}
	text, err := w.file("histories", "the histories", func() { w.runs(g, g.Calls, names, kind, runs) })
	if err != nil {
		return nil, err
	}
	return &Data{
		JSON:    text,
		Summary: fmt.Sprintf("%s with %s, from %s", countHistories(len(runs)), has, report.Count(g.Len(), "state")),
		Notes:   notes,
		Warning: warning,
	}, nil
}

// byPairs chooses the histories of a module without a variable kind. runs has them with their states.
func byPairs(p *resolve.Program, m *resolve.Module, vars []*core.Var, mutants []*mutant.Mutant, o Options, stop func() error, g *check.Graph, names []string) (runs []run, picked *picked, notes []string, err error) {
	allowed := slices.ContainsFunc(g.Calls, func(c exec.Call) bool { return len(c.Refused) == 0 })
	if err := checkCalls(m, o.step, g.Calls, allowed); err != nil {
		return nil, nil, nil, err
	}
	picker, err := newPicker(stop, g, names, o.step)
	if err != nil {
		return nil, nil, nil, err
	}
	unnoticed, err := picker.noticeAll(o, m.Name, vars, mutantsOf(p, m, mutants))
	if err != nil {
		return nil, nil, nil, err
	}
	picked, err = picker.pick(o.MaxSteps, o.MaxStepsKey)
	if err != nil {
		return nil, nil, nil, err
	}
	for _, h := range picked.histories {
		if err := stop(); err != nil {
			return nil, nil, nil, err
		}
		runs = append(runs, picker.run(h))
	}
	notes = unnoticed
	if picked.unclear != nil {
		_, calls := g.Steps(picker.order[picked.unclear.state()])
		notes = append(notes, unclearCall(g.Calls[calls[picked.unclear.step()]]))
	}
	return runs, picked, notes, nil
}

func countHistories(n int) string {
	if n == 1 {
		return "1 history"
	}
	return fmt.Sprintf("%d histories", n)
}

// checkCalls returns an error if a test could do nothing with the steps. allowed says whether the spec allows one at all.
func checkCalls(m *resolve.Module, step string, calls []exec.Call, allowed bool) error {
	if !allowed {
		why := ""
		if len(calls) > 0 {
			why = ", and the code must refuse every call"
		}
		return fmt.Errorf("the module %s has no histories: %s allows no step%s, so a test would test nothing", m.Name, step, why)
	}
	for _, c := range calls {
		for j, a := range c.Data {
			if slices.ContainsFunc(c.Data[:j], func(b exec.Arg) bool { return a.Name == b.Name }) {
				return fmt.Errorf("a step of the action %s has two values with the name %s, so a test could not tell them apart. Give the parameters and choices different names", c.Action, a.Name)
			}
		}
	}
	return nil
}

func unclearCall(c exec.Call) string {
	return fmt.Sprintf("%s can lead from one state to different ones, or has different answers there, and nothing says which one is right. Give each alternative an action of its own, and make each choice inside of it", exec.Event{Name: c.Action, Args: c.Data})
}

// run is a history: the states, and for a module without a variable kind the numbers of the calls that lead to each but the first.
type run struct{ states, calls []uint32 }

// runs writes each run as a list of states: the first one in full, and of the others what the step changed. It leaves out the variable kind, which only choose needs, and which is negative if
// there is none. Without it, each state but the first also has the step that leads there.
func (w *writer) runs(s states, calls []exec.Call, names []string, kind int, runs []run) {
	order := make([]int, len(names))
	for i := range order {
		order[i] = i
	}
	slices.SortFunc(order, func(a, b int) int { return cmp.Compare(names[a], names[b]) })
	// texts has the JSON of the values, since most of them occur often.
	type key struct {
		variable int
		number   uint32
	}
	texts := map[key][]byte{}
	w.put("[")
	for i, run := range runs {
		if i > 0 {
			w.put(",")
		}
		w.put("\n[")
		for j, state := range run.states {
			if j > 0 {
				w.put(",\n ")
			}
			w.put("{")
			n := 0
			if j > 0 && run.calls != nil {
				w.step(calls[run.calls[j-1]])
				n++
			}
			for _, variable := range order {
				v, number := s.Value(state, variable)
				if variable == kind {
					continue
				}
				if j > 0 {
					if _, before := s.Value(run.states[j-1], variable); before == number {
						continue
					}
				}
				k := key{variable, number}
				if texts[k] == nil {
					texts[k] = w.part("the variable "+names[variable], v)
				}
				w.key(n, names[variable])
				w.add(texts[k])
				n++
			}
			w.put("}")
		}
		w.put("]")
	}
	w.put("\n]")
}
