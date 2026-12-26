package eval

import (
	"errors"
	"fmt"
	"slices"
	"strings"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// Explainer runs single steps again, to say what happened in them. Its closures note every
// call and choice, which would slow down the search. So the search does not use it.
type Explainer struct {
	w *Worker
	// branches are those of the actions so far.
	branches map[string][]*Branch
}

// NewExplainer prepares a spec, as Compile does. It stops soon after stop becomes true.
func NewExplainer(spec *ir.Spec, stop *atomic.Bool, names ...string) (*Explainer, error) {
	m, err := compile(spec, true, names...)
	if err != nil {
		return nil, err
	}
	return &Explainer{m.Worker(stop), map[string][]*Branch{}}, nil
}

// Event is an action that a step took, or a value that it chose. Among the calls around a
// mistake, it can also be a call of any other definition.
type Event struct {
	// Name is that of the definition, or of the nondet.
	Name string
	// Picked is the value of a nondet. It is nil for a call.
	Picked value.Value
	// Args are the arguments of a call that are values.
	// A variable that the call might assign to is not among them.
	Args []Arg
	// Depth is how many actions of the list are around this one.
	Depth int
	// Pos is where the call or the nondet is, or empty.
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
		args = append(args, fmt.Sprintf("%s = %v", a.Name, a.Value))
	}
	return e.Name + "(" + strings.Join(args, ", ") + ")"
}

// Mistake is a mistake in a spec that shows only when it runs.
type Mistake struct {
	Err *value.Error
	// Pos is the innermost expression that failed. It is empty if nothing in particular
	// did, as when a step leaves out a variable.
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
	// call is the index of the note that a noteEnd belongs to.
	call int
	n    *node
	args []Arg
	v    value.Value
}

type noteKind int

const (
	noteCall   noteKind = iota // a call in a condition or a value
	noteAction                 // a call of an action
	noteEnd                    // the action is over, and the step goes on after it
	notePick
)

// errFound ends a step when it has reached the state in question.
var errFound = errors.New("found")

// Step returns what the first way from one state to another does in a branch of an action, as
// Branches counts them. from is nil if the action is an initial one. The events are nil if there
// is no such way, or if Step was stopped.
func (x *Explainer) Step(action string, branch int, from, to State) []Event {
	bs, ok := x.branches[action]
	if !ok {
		bs = x.w.m.Branches(action)
		x.branches[action] = bs
	}
	// The branch alone could not tell the actions around it.
	events, _ := x.step(action, bs[branch].path, from, to)
	return events
}

// StepMistake returns the first mistake that an action runs into, or nil. It is a *Mistake, but
// without places in the spec it can be a *value.Error. If the explainer was stopped, it is
// ErrStopped.
func (x *Explainer) StepMistake(action string, from State) error {
	_, err := x.step(action, nil, from, nil)
	return err
}

func (x *Explainer) step(action string, path map[*node]int, from, to State) ([]Event, error) {
	w := x.w
	w.path = path
	w.notes = w.notes[:0]
	d := w.m.defs[action]
	var out []Event
	err := w.in(from, func() {
		d.body.act(w, w.push(d.slots), func() {
			if err := w.missing(); err != nil {
				panic(&Mistake{Err: err, Done: w.done()})
			}
			if to != nil && slices.EqualFunc(w.next, to, value.Equal) {
				out = w.done()
				panic(errFound)
			}
		})
	})
	if err == errFound {
		return out, nil
	}
	return nil, err
}

// Property returns the mistake that evaluating a property in a state runs into, or nil. Its type
// is as for StepMistake.
func (x *Explainer) Property(name string, s State) error {
	x.w.notes = x.w.notes[:0]
	_, err := x.w.Eval(name, s)
	return err
}

// done returns the actions and choices so far.
func (w *Worker) done() []Event {
	out := []Event{}
	depth := 0
	for _, n := range w.notes {
		switch n.kind {
		case noteAction:
			out = append(out, Event{Name: n.n.name, Args: slices.Clone(n.args), Depth: depth, Pos: n.n.pos})
			depth++
		case noteEnd:
			depth--
		case notePick:
			out = append(out, Event{Name: n.n.name, Picked: n.v, Depth: depth, Pos: n.n.pos})
		}
	}
	return out
}

// calls returns the calls around the current place.
func (w *Worker) calls() []Event {
	over := map[int]bool{}
	var out []Event
	for i, n := range slices.Backward(w.notes) {
		switch {
		case n.kind == noteEnd:
			over[n.call] = true
		case n.kind != notePick && !over[i]:
			out = append(out, Event{Name: n.n.name, Args: slices.Clone(n.args), Pos: n.n.pos})
		}
	}
	slices.Reverse(out)
	for i := range out {
		out[i].Depth = i
	}
	return out
}

// isCall reports whether the node calls something with a name in the source.
func (n *node) isCall() bool {
	switch n.kind {
	case kDef, kLocal:
		return n.name != ""
	case kCall:
		return true
	case kInline:
		// If it is there again, it is an argument, and not the call.
		return !n.again
	}
	return false
}

// locate adds the place of a node to a mistake that passes through it, unless one inside it
// has done so.
func (w *Worker) locate(n *node) {
	r := recover()
	if r == nil {
		return
	}
	if e, ok := r.(*value.Error); ok && n.pos.File != nil {
		r = &Mistake{Err: e, Pos: n.pos, Calls: w.calls(), Done: w.done()}
	}
	panic(r)
}

// watch makes an expression note calls and find mistakes, in the explaining mode.
func (m *Model) watch(n *node, e expr) expr {
	if !m.explain || n.kind == kLit || n.kind == kSlot || n.kind == kLambda {
		return e
	}
	call := n.isCall()
	return func(w *Worker, f frame) value.Value {
		defer w.locate(n)
		before := len(w.notes)
		if call {
			w.notes = append(w.notes, note{kind: noteCall, n: n})
		}
		v := e(w, f)
		w.notes = w.notes[:before]
		return v
	}
}

// watchAct does the same for an action.
func (m *Model) watchAct(n *node, a action) action {
	if !m.explain {
		return a
	}
	call := n.isCall()
	return func(w *Worker, f frame, k func()) {
		defer w.locate(n)
		if !call {
			a(w, f, k)
			return
		}
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: noteAction, n: n})
		a(w, f, func() {
			end := len(w.notes)
			w.notes = append(w.notes, note{kind: noteEnd, call: before})
			k()
			w.notes = w.notes[:end]
		})
		w.notes = w.notes[:before]
	}
}

// watchAny makes an any{} take only the part on the path of the branch in question. No any{} is
// inside itself, so this one is not in the branch again.
func (m *Model) watchAny(n *node, a action) action {
	if !m.explain {
		return a
	}
	return func(w *Worker, f frame, k func()) {
		if i, ok := w.path[n]; ok {
			n.args[i].act(w, f, k)
			return
		}
		a(w, f, k)
	}
}

// condition returns the expression of a condition. In the explaining mode, it fails in its own
// place if it is no Boolean. Otherwise the place would be that of the action before it, since
// what follows an action runs inside it.
func (m *Model) condition(n *node) expr {
	e := n.expr
	if !m.explain {
		return e
	}
	return func(w *Worker, f frame) value.Value {
		defer w.locate(n)
		v := e(w, f)
		truth(v)
		return v
	}
}

// watchPick returns the body of a nondet, which notes the value in the explaining mode.
func (m *Model) watchPick(n *node) action {
	body := n.body.act
	if !m.explain {
		return body
	}
	return func(w *Worker, f frame, k func()) {
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: notePick, n: n, v: f[n.slot]})
		body(w, f, k)
		w.notes = w.notes[:before]
	}
}

// arguments returns the arguments of a call. In the explaining mode, they note their values in
// the call, which is the last note while they run.
func (m *Model) arguments(n *node) []expr {
	args := make([]expr, len(n.args))
	for i, a := range n.args {
		args[i] = a.expr
		if !m.explain || i >= len(n.names) {
			continue
		}
		args[i] = func(w *Worker, f frame) value.Value {
			v := a.expr(w, f)
			if _, ok := v.(*operator); !ok {
				last := &w.notes[len(w.notes)-1]
				last.args = append(last.args, Arg{n.names[i], v})
			}
			return v
		}
	}
	return args
}

// callOf returns a node for the calls of a definition that a built-in operator gets by its name, as
// in S.forall(ok). It is nil for other operators.
func callOf(n *node) *node {
	var l *lambda
	var name string
	switch n.kind {
	case kDef:
		l, name = n.def.lambda, n.def.name
	case kLocal:
		l, name = n.local.lambda, n.local.name
	}
	if name == "" || l.source.expr == nil {
		return nil
	}
	call := &node{kind: kCall, name: ir.Bare(name), pos: n.pos}
	for _, p := range l.source.expr.Params {
		call.names = append(call.names, ir.Bare(p.Name))
	}
	return call
}

// watchCallback makes a callback note its calls.
func (w *Worker) watchCallback(call *node, run func(...value.Value) value.Value) func(...value.Value) value.Value {
	return func(vs ...value.Value) value.Value {
		var args []Arg
		for i, v := range vs {
			if _, ok := v.(*operator); !ok && i < len(call.names) {
				args = append(args, Arg{call.names[i], v})
			}
		}
		before := len(w.notes)
		w.notes = append(w.notes, note{kind: noteCall, n: call, args: args})
		v := run(vs...)
		w.notes = w.notes[:before]
		return v
	}
}
