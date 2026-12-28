package exec

import (
	"fmt"
	"slices"
	"strings"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// Explainer runs single steps of a search again, to say what happened in them. It needs a model of its own with the option Explain, since to note every call and choice would slow
// down the search.
type Explainer struct {
	w        *Worker
	branches map[int][]*Branch
	// Tried is how many ways through an action it took so far.
	Tried int
}

// Explainer returns an explainer. It stops soon after stop becomes true.
func (m *Model) Explainer(stop *atomic.Bool) *Explainer {
	return &Explainer{w: m.Worker(stop), branches: map[int][]*Branch{}}
}

// Event is an action that a step took, or a value that it chose. Among the calls around a mistake, it can also be a call of any other definition.
type Event struct {
	// Name is that of the definition, or of the nondet.
	Name string
	// Picked is the value of a nondet. It is nil for a call.
	Picked value.Value
	// Args are the arguments of a call that are values. A variable that the call assigns to is not among them.
	Args []Arg
	// Depth is how many actions of the list are around this one.
	Depth int
	// Pos is where the call or the nondet is.
	Pos syntax.Pos
}

// Arg is an argument of a call.
type Arg struct {
	Name  string
	Value value.Value
}

func (e Event) String() string {
	if e.Picked != nil {
		return fmt.Sprintf("%s = %v", e.Name, e.Picked)
	}
	if len(e.Args) == 0 {
		return e.Name
	}
	var args []string
	for _, a := range e.Args {
		if a.Name == "_" {
			// The parameter has no name in the source.
			args = append(args, a.Value.String())
			continue
		}
		args = append(args, fmt.Sprintf("%s = %v", a.Name, a.Value))
	}
	return e.Name + "(" + strings.Join(args, ", ") + ")"
}

// Mistake is a mistake in a spec that shows only when it runs.
type Mistake struct {
	Err *value.Error
	// Pos is the innermost expression that failed. It is empty if nothing in particular did, as when a step leaves out a variable.
	Pos syntax.Pos
	// Calls are the calls around it, with the innermost last.
	Calls []Event
	// Done is what the step did before. It is empty for a property.
	Done []Event
}

func (m *Mistake) Error() string {
	if m.Pos.File == nil {
		return m.Err.Error()
	}
	return fmt.Sprintf("%v: %v", m.Pos, m.Err)
}
func (m *Mistake) Unwrap() error { return m.Err }

// note is an event while it happens.
type note struct {
	kind noteKind
	name string
	pos  syntax.Pos
	args []Arg
	v    value.Value
}

type noteKind int

const (
	noteCall   noteKind = iota // a call in a condition or a value
	noteAction                 // a call of an action
	noteEnd                    // the last call of an action that is not over yet is over
	notePick
)

// Step returns what the first way from one state to another does in a branch of an action, as Branches counts them. from is nil if the action is an initial one. The events are nil
// if there is no such way, or if the explainer was stopped.
func (x *Explainer) Step(condition, branch int, from, to State) []Event {
	events, _ := x.step(condition, x.path(condition, branch), from, to)
	return events
}

// StepMistake returns the first mistake that a branch of an action runs into, or nil. It is a *Mistake, or ErrStopped if the explainer was stopped.
func (x *Explainer) StepMistake(condition, branch int, from State) error {
	_, err := x.step(condition, x.path(condition, branch), from, nil)
	return err
}

// path returns the way to a branch in the whole action. The branch alone could not tell the actions around it.
func (x *Explainer) path(condition, branch int) map[*core.Any]int {
	bs, ok := x.branches[condition]
	if !ok {
		bs = x.w.m.Branches(condition)
		x.branches[condition] = bs
	}
	return bs[branch].path
}

func (x *Explainer) step(condition int, path map[*core.Any]int, from, to State) (out []Event, err error) {
	w := x.w
	w.path, w.notes = path, w.notes[:0]
	fn := w.m.conditions[condition]
	arrive := func(w *Worker, _ frame) {
		x.Tried++
		if err := w.missing(); err != nil {
			panic(&Mistake{Err: err, Done: w.done()})
		}
		if to != nil && slices.EqualFunc(w.next, to, value.Equal) {
			out = w.done()
			panic(ErrFound)
		}
	}
	err = w.in(from, func() {
		w.returns = append(w.returns, back{arrive, nil})
		fn.search.run(w, w.push(fn.slots))
	})
	if err == ErrFound {
		return out, nil
	}
	return nil, err
}

// Property returns the mistake that evaluating a condition in a state runs into, or nil.
func (x *Explainer) Property(condition int, s State) error {
	return x.property(x.w.m.conditions[condition], s)
}

// Assumption is Property for an assumption.
func (x *Explainer) Assumption(i int) error { return x.property(x.w.m.assumptions[i], nil) }

func (x *Explainer) property(fn *function, s State) error {
	x.w.notes = x.w.notes[:0]
	_, err := x.w.eval(fn, s)
	return err
}

// done returns the actions and choices so far.
func (w *Worker) done() []Event {
	out := []Event{}
	depth := 0
	for _, n := range w.notes[min(w.since, len(w.notes)):] {
		switch n.kind {
		case noteAction:
			out = append(out, Event{Name: n.name, Args: slices.Clone(n.args), Depth: depth, Pos: n.pos})
			depth++
		case noteEnd:
			// In a run, the call can have started in an earlier step.
			depth = max(0, depth-1)
		case notePick:
			out = append(out, Event{Name: n.name, Picked: n.v, Depth: depth, Pos: n.pos})
		}
	}
	return out
}

// calls returns the calls around the current place.
func (w *Worker) calls() []Event {
	var out []Event
	over := 0
	for _, n := range slices.Backward(w.notes) {
		switch {
		case n.kind == noteEnd:
			over++
		case n.kind == noteAction && over > 0:
			over--
		case n.kind != notePick:
			out = append(out, Event{Name: n.name, Args: slices.Clone(n.args), Pos: n.pos})
		}
	}
	slices.Reverse(out)
	for i := range out {
		out[i].Depth = i
	}
	return out
}

// locate adds a place to a mistake that passes through it, unless one inside it has done so.
func (w *Worker) locate(pos syntax.Pos) {
	r := recover()
	if r == nil {
		return
	}
	if e, ok := r.(*value.Error); ok {
		r = &Mistake{Err: e, Pos: pos, Calls: w.calls(), Done: w.done()}
	}
	panic(r)
}

func located(e expr, pos syntax.Pos) expr {
	return func(w *Worker, f frame) value.Value {
		defer w.locate(pos)
		return e(w, f)
	}
}

// failAt reports a mistake at a place.
func (w *Worker) failAt(pos syntax.Pos, code, format string, args ...any) {
	if w.m.Explain {
		defer w.locate(pos)
	}
	value.Fail(code, format, args...)
}

// watched makes a call in a value note itself.
func watched(name string, pos syntax.Pos, call expr) expr {
	return func(w *Worker, f frame) value.Value {
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: noteCall, name: name, pos: pos})
		v := call(w, f)
		w.notes = w.notes[:before]
		return v
	}
}

// argue evaluates an argument. The call is the last note.
func (w *Worker) argue(name string, a expr, f frame) value.Value {
	call := len(w.notes) - 1
	v := a(w, f)
	w.notes[call].args = append(w.notes[call].args, Arg{name, v})
	return v
}

// watchArguments is a call whose arguments are in the note.
func (c *compiler) watchArguments(d *function, args []expr) expr {
	return func(w *Worker, f frame) value.Value {
		sp := w.sp
		g := w.push(d.slots)
		for i, a := range args {
			g[d.params[i]] = w.argue(d.Params[i].Name, a, f)
		}
		v := d.value.run(w, g)
		w.sp = sp
		return v
	}
}

// arguments notes the arguments of a call that is written out. This must not count as a read of a variable, since only the note needs it. A variable without a value has none in the
// note either.
func (c *compiler) arguments(fn *function, call *core.Written) func(w *Worker, f frame) {
	args := make([]expr, len(call.Args))
	for i, a := range call.Args {
		if v, ok := a.Is.(*core.Read); ok {
			args[i] = func(w *Worker, _ frame) value.Value {
				if w.cur == nil {
					return nil
				}
				return w.cur[v.Var.Index]
			}
			continue
		}
		args[i] = c.get(fn.local(a.Is.(*core.Get).Local)).run
	}
	return func(w *Worker, f frame) {
		last := len(w.notes) - 1
		for i, a := range args {
			if v := a(w, f); v != nil {
				w.notes[last].args = append(w.notes[last].args, Arg{call.Args[i].Name, v})
			}
		}
	}
}

func (c *compiler) watchNamed(fn *function, call *core.Written, body expr) expr {
	args := c.arguments(fn, call)
	return watched(call.Name, call.Pos, func(w *Worker, f frame) value.Value {
		args(w, f)
		return body(w, f)
	})
}

// started notes the call of an action that is written out.
func started(call *core.Written, args func(*Worker, frame), body step) step {
	return func(w *Worker, f frame) {
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: noteAction, name: call.Name, pos: call.Pos})
		args(w, f)
		body(w, f)
		w.notes = w.notes[:before]
	}
}

// entered notes the call of an action, and evaluates its arguments.
func entered(d *function, pos syntax.Pos, args []expr) func(w *Worker, f, g frame) {
	return func(w *Worker, f, g frame) {
		w.notes = append(w.notes, note{kind: noteAction, name: d.Name, pos: pos})
		for i, a := range args {
			g[d.params[i]] = w.argue(d.Params[i].Name, a, f)
		}
	}
}

// ended notes that the last call is over, and that the step goes on after it.
func ended(next step) step {
	return func(w *Worker, f frame) {
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: noteEnd})
		next(w, f)
		w.notes = w.notes[:before]
	}
}

// watchPick makes a nondet note its value.
func watchPick(p *core.Pick, slot int, body step) step {
	return func(w *Worker, f frame) {
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: notePick, name: p.Local.Name, pos: p.Pos, v: f[slot]})
		body(w, f)
		w.notes = w.notes[:before]
	}
}
