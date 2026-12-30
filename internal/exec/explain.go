package exec

import (
	"cmp"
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
	// declared and gets are those of core.Written, for an action, and of is that of core.UsedArgument.
	declared bool
	gets     []*core.Argument
	of       *core.Argument
}

type noteKind int

const (
	noteCall   noteKind = iota // a call in a condition or a value
	noteAction                 // a call of an action
	noteEnd                    // the last call of an action that is not over yet is over
	noteTry                    // a step tries an alternative of an any
	notePick
	noteArgument    // an argument that is an action begins
	noteArgumentEnd // it is over, and what the action does that got it goes on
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
	err = x.walk(condition, path, from, func(w *Worker) {
		if to != nil && slices.EqualFunc(w.next, to, value.Equal) {
			out = w.done()
			panic(ErrFound)
		}
	})
	if err == ErrFound {
		return out, nil
	}
	return nil, err
}

// walk calls arrive at the end of each way through an action.
func (x *Explainer) walk(condition int, path map[*core.Any]int, from State, arrive func(w *Worker)) error {
	w := x.w
	w.path, w.notes = path, w.notes[:0]
	fn := w.m.conditions[condition]
	end := func(w *Worker, _ frame) {
		x.Tried++
		if err := w.missing(); err != nil {
			panic(&Mistake{Err: err, Done: w.done()})
		}
		arrive(w)
	}
	return w.in(from, func() {
		w.returns = append(w.returns, back{end, nil})
		fn.search.run(w, w.push(fn.slots))
	})
}

// Call is the action that a step takes, as a test of real code needs it.
type Call struct {
	// Action is the first action that the chosen alternative of the last any calls, without the names of modules and instances. If it calls none, the one around that any counts. If one of its arguments
	// is itself an action, that counts instead. Only what is declared as action can be one. Action is empty if the step calls none.
	//
	// This is mbt::actionTaken of Quint with a few exceptions: docs/design.md.
	Action string
	// Data are its arguments and the choices inside it. A parameter with the name _ is not among them, and neither is an operator, an action, or a variable that the action assigns to.
	Data []Arg
}

// Compare gives calls an order that depends only on what they say.
func (c Call) Compare(d Call) int {
	return cmp.Or(strings.Compare(c.Action, d.Action), slices.CompareFunc(c.Data, d.Data, func(a, b Arg) int {
		return cmp.Or(strings.Compare(a.Name, b.Name), value.Compare(a.Value, b.Value))
	}))
}

// Calls calls yield for each way through an action from a state, with the state after it. yield must copy the state to keep it, and must not use the explainer.
//
// If skip is true, a mistake only ends the ways that run into it, and Calls goes on with the next choice.
func (x *Explainer) Calls(condition int, from State, skip bool, yield func(to State, c Call)) error {
	x.w.skip = skip
	defer func() { x.w.skip = false }()
	return x.walk(condition, nil, from, func(w *Worker) { yield(w.next, w.call()) })
}

// call returns the call of a step that is over.
func (w *Worker) call() Call {
	notes := w.notes[min(w.since, len(w.notes)):]
	// at is the action so far, and open is true if the next one counts.
	type found struct {
		at   int
		open bool
	}
	// in returns what holds at the start of an argument: an action in it counts more than the one that gets it.
	in := func(f found, of *core.Argument) found {
		f.open = f.open || f.at >= 0 && slices.Contains(notes[f.at].gets, of)
		return f
	}
	now := found{at: -1, open: true}
	// before has what was found before each argument in progress.
	var before []found
	// around is now without the calls that are over, and outer has what it was before each call and each argument in progress.
	around := now
	var outer []found
	for i, n := range notes {
		switch n.kind {
		case noteTry:
			// If the alternative calls nothing, the action around the any counts, and not one before the any.
			around.open = true
			now = around
		case noteAction:
			outer = append(outer, around)
			if n.declared && now.open {
				now = found{at: i}
			}
			if n.declared && around.open {
				around = found{at: i}
			}
		case noteEnd:
			around, outer = outer[len(outer)-1], outer[:len(outer)-1]
		case noteArgument:
			before, outer = append(before, now), append(outer, around)
			now, around = in(now, n.of), in(around, n.of)
		case noteArgumentEnd:
			around, outer = outer[len(outer)-1], outer[:len(outer)-1]
			last := before[len(before)-1]
			before = before[:len(before)-1]
			if now.at == last.at {
				now = last
			} else if !last.open {
				now.open = false
			}
		}
	}
	at := now.at
	var c Call
	if at >= 0 {
		c.Action = Declared(notes[at].name)
		for _, a := range notes[at].args {
			if a.Name != "_" {
				c.Data = append(c.Data, a)
			}
		}
	}
	depth := 1
	for _, n := range notes[at+1:] {
		switch n.kind {
		case noteAction:
			depth++
		case noteEnd:
			depth--
		case notePick:
			c.Data = append(c.Data, Arg{n.name, n.v})
		}
		if depth == 0 {
			break
		}
	}
	// JSON has no order for them, so the same data in another order are the same call.
	slices.SortStableFunc(c.Data, func(a, b Arg) int { return strings.Compare(a.Name, b.Name) })
	return c
}

// Declared returns the name that something is declared with, without those of modules and instances.
func Declared(name string) string { return name[strings.LastIndex(name, ":")+1:] }

// tried notes that a step tries an alternative.
func tried(alternative step) step {
	return func(w *Worker, f frame) {
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: noteTry})
		w.attempt(alternative, f)
		w.notes = w.notes[:before]
	}
}

// attempt goes on with a choice. If the worker skips mistakes, one there only ends this choice. The caller forgets the notes.
func (w *Worker) attempt(s step, f frame) {
	if !w.skip {
		s(w, f)
		return
	}
	sp, active, next, returns := w.sp, w.active, slices.Clone(w.next), slices.Clone(w.returns)
	defer func() {
		switch r := recover().(type) {
		case nil:
		case *value.Error, *Mistake:
			w.sp, w.active = sp, active
			copy(w.next, next)
			w.returns = append(w.returns[:0], returns...)
		default:
			panic(r)
		}
	}()
	s(w, f)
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
		case n.kind == noteAction || n.kind == noteCall:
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
		w.notes = append(w.notes, note{kind: noteAction, name: call.Name, pos: call.Pos, declared: call.Declared, gets: call.Gets})
		args(w, f)
		body(w, f)
		w.notes = w.notes[:before]
	}
}

// entered notes the call of an action, and evaluates its arguments.
func entered(d *function, call *core.Do, args []expr) func(w *Worker, f, g frame) {
	return func(w *Worker, f, g frame) {
		w.notes = append(w.notes, note{kind: noteAction, name: cmp.Or(call.Name, d.Name), pos: call.Pos, declared: call.Name != ""})
		for i, a := range args {
			g[d.params[i]] = w.argue(d.Params[i].Name, a, f)
		}
	}
}

// noted makes a note, and goes on.
func noted(n note, next step) step {
	return func(w *Worker, f frame) {
		before := len(w.notes)
		w.notes = append(w.notes, n)
		next(w, f)
		w.notes = w.notes[:before]
	}
}

// watchPick makes a nondet note its value.
func watchPick(p *core.Pick, slot int, body step) step {
	return func(w *Worker, f frame) {
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: notePick, name: p.Local.Name, pos: p.Pos, v: f[slot]})
		w.attempt(body, f)
		w.notes = w.notes[:before]
	}
}
