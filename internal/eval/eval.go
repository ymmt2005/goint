// Package eval runs a spec: it finds the next states of a state, and evaluates
// properties of one.
//
// It turns each expression into a Go closure. An action becomes a generator, which calls
// a continuation once for each way to take it. So all{} chains its parts, any{} tries
// each of them, and an assignment is undone when the continuation returns.
package eval

import (
	"errors"
	"fmt"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/value"
)

// frame has the values of the names in one call of a definition.
//
// Every name has a slot of its own, so an expression must never be active twice in the
// same frame: the inner one would overwrite what the outer one still needs. Three things
// could make that happen, and each gets another frame:
//
//   - A call of an operator that was passed as a value, since it may lead back to the
//     operator that calls it. It gets a copy of the frame around the operator.
//   - A call of an action, since the rest of the step runs before the call is over, and
//     may have the same call in it.
//   - An action that is the argument of a call, since the body can use its parameter twice.
//
// Any other call of a definition inside an expression uses the frame as it is. Quint has no
// recursion, so it cannot lead back to itself. A definition of the module always gets a new
// frame.
type frame = []value.Value

type (
	expr   func(w *Worker, f frame) value.Value
	action func(w *Worker, f frame, k func())
)

// Model is a spec that is ready to run. It is safe for concurrent use.
type Model struct {
	// Vars are the names of the state variables, in the order of a state.
	Vars []string

	defs  map[string]*def
	count int
	// explain makes the closures note what they do. See Explainer.
	explain bool
}

// State has a value for each variable.
type State []value.Value

// Compile prepares a spec. The names are the definitions to run later, such as the
// initial action, the step and the invariants.
func Compile(spec *ir.Spec, names ...string) (*Model, error) {
	return compile(spec, false, names...)
}

func compile(spec *ir.Spec, explain bool, names ...string) (*Model, error) {
	r := &resolver{vars: map[string]int{}, defs: map[string]*def{}, raw: map[string]*ir.Def{}, targets: map[*ir.Expr][]bool{}}
	for i, v := range spec.Vars {
		r.vars[v] = i
	}
	for _, d := range spec.Defs {
		r.raw[d.Name] = d
	}
	for _, name := range names {
		if r.raw[name] == nil {
			return nil, fmt.Errorf("the spec has no definition %s", name)
		}
		d, err := r.def(name)
		if err != nil {
			return nil, err
		}
		if len(d.params) > 0 {
			return nil, fmt.Errorf("%s has parameters", name)
		}
	}
	m := &Model{Vars: slices.Clone(spec.Vars), defs: r.defs, count: len(r.order), explain: explain}
	for _, d := range r.order {
		m.compile(d.body)
	}
	return m, nil
}

// cell keeps a value that is computed once.
type cell struct {
	done atomic.Pointer[value.Value]
	mu   sync.Mutex
}

func (c *cell) get(w *Worker, f frame, e expr) value.Value {
	if v := c.done.Load(); v != nil {
		return *v
	}
	// If e panics, the next caller tries again and gets the same error.
	c.mu.Lock()
	defer c.mu.Unlock()
	if v := c.done.Load(); v != nil {
		return *v
	}
	touches := w.touches
	v := value.Settle(keep(e(w, f)))
	w.mustNotTouch(touches)
	c.done.Store(&v)
	return v
}

// keep refuses to store an operator, because its frame does not live on.
func keep(v value.Value) value.Value {
	if l, ok := v.(*operator); ok && l.frame != nil {
		value.Fail("QNT501", "A definition without parameters cannot give an operator")
	}
	return v
}

// operator is a lambda, or a definition with parameters, that is passed as an argument.
type operator struct {
	*lambda
	// frame has the names around the lambda. It is nil for a definition of the module.
	frame frame
	slots int
}

// enter returns a frame for a call of the operator.
func (o *operator) enter(w *Worker) frame {
	if o.frame == nil {
		return w.push(o.slots)
	}
	return w.enter(o.frame)
}

func (o *operator) Hash() uint64 {
	value.Fail("QNT501", "An operator cannot be part of a value")
	return 0
}
func (o *operator) String() string { return "<operator>" }

// stackSize is how many values the calls in progress can have before they use the heap.
const stackSize = 1 << 14

// Worker runs a model on one goroutine.
type Worker struct {
	m         *Model
	cur, next State
	stack     frame
	sp        int

	// vals has the values of the definitions without parameters in the state with the
	// number in valsAt.
	vals   []value.Value
	valsAt []uint64
	at     uint64
	// memos has the results of pure definitions with parameters.
	memos []memo

	// read has the variables that were read since the last call of in, and touches counts
	// the reads.
	read    []bool
	touches uint64

	stop *atomic.Bool
	// notes are what happened on the way to the current place. Only an Explainer has them.
	notes []note
	// path is that of the branch that an Explainer runs, or nil for all of them.
	path map[*node]int
}

// ErrStopped is what Next, Holds and Eval return after the worker was told to stop.
var ErrStopped = errors.New("stopped")

// poll ends the evaluation if the worker shall stop. A loop calls it for each element,
// since a single one can run for longer than anybody waits. The loops in package value
// do not, but the sizes of values are limited. So such a loop can take a second or so, and
// this looks at stop every time.
func (w *Worker) poll() {
	if w.stop.Load() {
		panic(ErrStopped)
	}
}

// mustNotTouch makes sure that nothing has read a variable since touches was the count.
// A value that is kept for all states must not depend on one.
func (w *Worker) mustNotTouch(touches uint64) {
	if w.touches != touches {
		panic("goint: a value that depends on the state was taken for a constant")
	}
}

// Worker returns a new worker. It stops soon after stop becomes true.
func (m *Model) Worker(stop *atomic.Bool) *Worker {
	return &Worker{
		stop: stop, read: make([]bool, len(m.Vars)),
		m: m, next: make(State, len(m.Vars)), stack: make(frame, stackSize),
		vals: make([]value.Value, m.count), valsAt: make([]uint64, m.count),
		memos: make([]memo, m.count),
	}
}

// push returns a frame. The caller sets w.sp back when it is done with it.
func (w *Worker) push(n int) frame {
	if w.sp+n > len(w.stack) {
		return make(frame, n)
	}
	f := w.stack[w.sp : w.sp+n : w.sp+n]
	w.sp += n
	return f
}

// enter returns a copy of a frame, for a call of a lambda in it. The caller sets w.sp
// back when it is done with it.
func (w *Worker) enter(f frame) frame {
	g := w.push(len(f))
	copy(g, f)
	return g
}

// in runs f in a state, and returns the mistake of the spec that it runs into.
func (w *Worker) in(s State, f func()) (err error) {
	w.cur = s
	w.at++
	w.sp = 0
	clear(w.next)
	clear(w.read)
	defer func() {
		if r := recover(); r != nil {
			switch r := r.(type) {
			case *value.Error:
				err = r
			case *Mistake:
				err = r
			case error:
				if r != ErrStopped && r != errFound {
					panic(r)
				}
				err = r
			default:
				panic(r)
			}
		}
	}()
	f()
	return nil
}

// Next calls yield for each state that the branch of an action allows after s. It may do
// so more than once for the same state. s is nil for an initial action. yield must copy
// its argument to keep it, and must not use the worker.
func (w *Worker) Next(b *Branch, s State, yield func(State)) error {
	err := w.in(s, func() {
		f := w.push(b.slots)
		for _, set := range b.setup {
			set(w, f)
		}
		b.body.act(w, f, func() {
			if err := w.missing(); err != nil {
				panic(err)
			}
			yield(w.next)
		})
	})
	// The search skips a state if the branch ran on one with the same values of b.Reads.
	// If this run read nothing else, that is right, whatever analyze does.
	for i, read := range w.read {
		if read && !slices.Contains(b.Reads, i) {
			panic("goint: a branch reads " + w.m.Vars[i] + ", which its analysis did not find")
		}
	}
	return err
}

// missing returns the mistake that the step leaves out a variable, or nil.
func (w *Worker) missing() *value.Error {
	if i := slices.Index(w.next, nil); i >= 0 {
		return &value.Error{Code: "QNT502", Message: fmt.Sprintf("Variable %s not set", w.m.Vars[i])}
	}
	return nil
}

// Holds evaluates a property in a state.
func (w *Worker) Holds(property string, s State) (bool, error) {
	v, err := w.Eval(property, s)
	if err != nil {
		return false, err
	}
	b, ok := v.(value.Bool)
	if !ok {
		return false, errors.New(property + " is no Boolean")
	}
	return bool(b), nil
}

// Eval returns the value of a definition in a state.
func (w *Worker) Eval(name string, s State) (v value.Value, err error) {
	d := w.m.defs[name]
	err = w.in(s, func() { v = value.Normal(d.body.expr(w, w.push(d.slots))) })
	return v, err
}
