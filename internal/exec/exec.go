// Package exec runs a program of package core.
//
// It turns each expression into a Go closure. There is one compiler for values, and there are two for actions. In a search, an action goes on with the rest of the step for each
// way in which it is possible, and takes back its assignments after that. In a run, it takes one random way, and says whether it was possible.
//
// Package reference defines the results. All that makes this package faster can be switched off, and must not change a result. See Options.
package exec

import (
	"errors"
	"fmt"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// frame has the values of the locals in one call of a function. A local has one place that sets it, and no function calls itself. So nothing can overwrite a value that
// something still needs.
type frame = []value.Value

type (
	expr func(w *Worker, f frame) value.Value
	// step is an action of a search with all that follows it.
	step func(w *Worker, f frame)
	// try is an action of a run. If it is false, it has assigned nothing.
	try func(w *Worker, f frame) bool
)

// Options say what a program does while it runs.
type Options struct {
	// Runs is for a Runner. Otherwise, the program is for a search.
	Runs bool
	// Tests allows the actions that go through several states. It needs Runs.
	Tests bool
	// Explain makes it note what happens, which takes longer.
	Explain bool
	// Off switches optimizations off.
	Off Optimization
}

// Optimization is a set of optimizations.
type Optimization uint

const (
	// Constants computes what is always the same only once.
	Constants Optimization = 1 << iota
	// States computes a definition without parameters only once in a state.
	States
	// Memos keeps results of definitions that do not depend on the state.
	Memos
	// Early makes exists and forall stop when the result is known, if the condition cannot fail.
	Early
	// Split takes a step apart into branches, so that a search can skip those that depend on nothing new.
	Split
	// All has all optimizations.
	All = 1<<iota - 1
)

// State has a value for each variable.
type State []value.Value

// Model is a program that is ready to run. Its workers can run at the same time, but Branches compiles more, so nothing else may use the model meanwhile.
type Model struct {
	// Vars are the names of the variables, in the order of a state.
	Vars []string
	// Debugs is true if the program calls q::debug.
	Debugs bool

	conditions, assumptions []*function
	count                   int
	// refusals says for the place of each condition that can refuse a call whether it has done so. Only a model that explains knows them.
	refusals map[syntax.Pos]*atomic.Bool
	compiler *compiler
	Options
}

// New prepares a program. If the error is of the type syntax.Errors, the spec has something that goint cannot do.
func New(p *core.Program, o Options) (*Model, error) {
	m := &Model{Options: o, refusals: map[syntax.Pos]*atomic.Bool{}}
	for _, at := range p.Refusals {
		m.refusals[at] = &atomic.Bool{}
	}
	for _, v := range p.Vars {
		m.Vars = append(m.Vars, v.Name)
	}
	c := &compiler{m: m, functions: map[*core.Func]*function{}}
	m.compiler = c
	for _, f := range p.Conditions {
		if f.Formula != nil {
			c.formula(f.Formula)
			m.conditions = append(m.conditions, nil)
			continue
		}
		m.conditions = append(m.conditions, c.root(f))
	}
	for _, f := range p.Assumptions {
		m.assumptions = append(m.assumptions, c.root(f))
	}
	if len(c.errs) > 0 {
		return nil, c.errs
	}
	return m, nil
}

// Worker runs a model on one goroutine.
type Worker struct {
	m         *Model
	cur, next State
	stack     frame
	sp        int
	// returns has what follows the calls in progress of a search.
	returns []back
	yield   func(State)
	// callbacks are for operators in progress. active of them are in use.
	callbacks []*callback
	active    int

	// at is the number of the current state, and states the last number.
	at, states uint64
	// after is the state after the current one, with its number, while the worker evaluates a condition on a step.
	after   State
	afterAt uint64
	// vals has the values of the definitions without parameters in the state with the number in valsAt.
	vals   []value.Value
	valsAt []uint64
	memos  []memo

	// read has the variables that were read since the last call of in, and touches counts the reads.
	read    []bool
	touches uint64

	stop *atomic.Bool

	// notes are what happened on the way to the current place, if the model explains.
	notes []note
	// path is that of the branch that an Explainer runs, or nil for all of them.
	path map[*core.Any]int
	// skip is true if a mistake only ends the choice that leads to it.
	skip bool
	// tests is true if the calls are for a test. Then reasons are why the code must refuse the current one, and answer is what it must answer.
	tests   bool
	reasons []refusing
	answer  pending

	// random is the source of the choices of a Runner.
	random Random
	// choices has a choice for each nondet around the current place, and choosing counts them.
	choices  []*value.Choice
	choosing int
	// trace has the states of a run so far, if it is explained. since is the number of the first note after the last of them.
	trace *RunTrace
	since int
	// looks is true while a run evaluates a property.
	looks bool
}

// back is what follows a call.
type back struct {
	next step
	f    frame
}

// stackSize is how many values the calls in progress can have before they use the heap.
const stackSize = 1 << 14

// ErrStopped is what a worker returns after it was told to stop.
var ErrStopped = errors.New("stopped")

// ErrFound is what Next returns after its callback has seen enough and panicked with this.
var ErrFound = errors.New("found")

// Worker returns a new worker. It stops soon after stop becomes true.
func (m *Model) Worker(stop *atomic.Bool) *Worker {
	return &Worker{
		m: m, stop: stop, read: make([]bool, len(m.Vars)), next: make(State, len(m.Vars)), stack: make(frame, stackSize),
		vals: make([]value.Value, m.count), valsAt: make([]uint64, m.count), memos: make([]memo, m.count),
	}
}

// poll ends the evaluation if the worker shall stop. A loop calls it for each element, since a single one can run for longer than anybody waits. The loops in package value do
// not, but the sizes of values are limited. So such a loop can take a second or so.
func (w *Worker) poll() {
	if w.stop.Load() {
		panic(ErrStopped)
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

// begin goes on to another state.
func (w *Worker) begin(s State) {
	w.cur = s
	w.states++
	w.at = w.states
}

// sets reports whether the current state has all these variables. Every state of a search has them, but the initial action has no state yet, and an action of a run can forget some.
func (w *Worker) sets(vars []int) bool {
	for _, i := range vars {
		if w.cur == nil || w.cur[i] == nil {
			return false
		}
	}
	return true
}

// in runs f in a state, and returns the mistake of the spec that it runs into.
func (w *Worker) in(s State, f func()) (err error) {
	w.begin(s)
	return w.safely(f)
}

// safely is in for the current state.
func (w *Worker) safely(f func()) (err error) {
	w.sp, w.choosing, w.active, w.returns = 0, 0, 0, w.returns[:0]
	clear(w.next)
	clear(w.read)
	defer func() {
		switch r := recover().(type) {
		case nil:
		case *value.Error:
			err = r
		case *Mistake:
			err = r
		case error:
			if r != ErrStopped && r != ErrFound {
				panic(r)
			}
			err = r
		default:
			panic(r)
		}
	}()
	f()
	return nil
}

// missing returns the mistake that the step leaves out a variable, or nil.
func (w *Worker) missing() *value.Error {
	if i := slices.Index(w.next, nil); i >= 0 {
		return &value.Error{Code: "QNT502", Message: fmt.Sprintf("Variable %s not set", w.m.Vars[i])}
	}
	return nil
}

// Holds evaluates a condition that is a property in a state.
func (w *Worker) Holds(condition int, s State) (bool, error) {
	return w.holds(w.m.conditions[condition], s)
}

// Assumption evaluates an assumption. There is no state yet.
func (w *Worker) Assumption(i int) (bool, error) { return w.holds(w.m.assumptions[i], nil) }

func (w *Worker) holds(f *function, s State) (bool, error) {
	v, err := w.eval(f, s)
	return err == nil && truth(v), err
}

// Eval returns the value of a condition in a state.
func (w *Worker) Eval(condition int, s State) (value.Value, error) {
	return w.eval(w.m.conditions[condition], s)
}

func (w *Worker) eval(f *function, s State) (v value.Value, err error) {
	err = w.in(s, func() { v = value.Normal(f.value.run(w, w.push(f.slots))) })
	return v, err
}

// mustNotTouch makes sure that nothing has read a variable since touches was the count. A value that is kept for all states must not depend on one.
func (w *Worker) mustNotTouch(touches uint64) {
	if w.touches != touches {
		panic("goint: a value that depends on the state was taken for a constant")
	}
}

// settle is value.Settle, but not in a run. There, a set stays a description, since a choice from it depends on that.
func (m *Model) settle(v value.Value) value.Value {
	if m.Runs {
		return v
	}
	return value.Settle(v)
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
	v := w.m.settle(e(w, f))
	w.mustNotTouch(touches)
	c.done.Store(&v)
	return v
}

// kept is there in place of a local until something needs it, if that may be in a later state.
type kept struct {
	cur State
	at  uint64
}

func (*kept) Hash() uint64   { panic("goint: a definition is part of a value") }
func (*kept) String() string { return "<definition>" }

func truth(v value.Value) bool { return bool(v.(value.Bool)) }

// compiler makes the closures.
type compiler struct {
	m         *Model
	functions map[*core.Func]*function
	errs      syntax.Errors
}

// function is a core.Func.
type function struct {
	*core.Func
	index, slots int
	params       []int
	locals       map[*core.Local]*local

	value *code
	// The actions are compiled when something needs them.
	search *action
	run    try
	cell   cell
}

// local is a core.Local in a function.
type local struct {
	slot int
	// is is the definition if it is computed when something needs it.
	is   *code
	kept bool
}

// info says what an expression does.
type info struct {
	// reads are the variables that it depends on.
	reads bits
	// free are the slots that something around it sets.
	free bits
	// partial says that the evaluation can fail, such as a read of a missing key.
	partial bool
	// says is true if it calls q::debug in a model that explains. Its value must not be kept for longer than Quint keeps one, since each evaluation has a message.
	says bool
	// steps is true if it depends on the next state, too.
	steps bool
	// weight estimates how much work the evaluation is.
	weight int
}

const maxWeight = 1 << 20

func (i *info) add(j info) {
	i.reads, i.free = i.reads.union(j.reads), i.free.union(j.free)
	i.partial, i.says, i.steps = i.partial || j.partial, i.says || j.says, i.steps || j.steps
	i.weight = min(i.weight+j.weight, maxWeight)
}

// code is a compiled value.
type code struct {
	run expr
	info
	// constant is true if run needs no more than to load the value.
	constant bool
}

// action is a compiled action of a search.
type action struct {
	run step
	info
}

func (c *compiler) has(o Optimization) bool { return c.m.Off&o == 0 }

func (c *compiler) fail(pos syntax.Pos, format string, args ...any) {
	e := &syntax.Error{Span: syntax.Span{Pos: pos}, Code: "QNT501", Msg: fmt.Sprintf(format, args...)}
	if !slices.ContainsFunc(c.errs, func(x *syntax.Error) bool { return x.Pos == pos }) {
		c.errs = append(c.errs, e)
	}
}

// rootOf returns the definition that a condition stands for. If it is only the name of one, that is not a call for a reader of a trace.
func rootOf(f *core.Func) *core.Func {
	if v, ok := f.Value.(*core.Call); ok && f.Action == nil && len(v.Args) == 0 {
		return v.Func
	}
	if a, ok := f.Action.(*core.Do); ok && len(a.Args) == 0 {
		return a.Func
	}
	return f
}

func (c *compiler) root(f *core.Func) *function {
	f = rootOf(f)
	fn := c.function(f)
	if f.Action != nil && c.m.Runs {
		c.runner(fn)
	} else if f.Action != nil {
		c.searcher(fn)
	}
	return fn
}

// function compiles the value of a function.
func (c *compiler) function(f *core.Func) *function {
	if fn := c.functions[f]; fn != nil {
		return fn
	}
	fn := &function{Func: f, index: c.m.count, locals: map[*core.Local]*local{}}
	c.m.count++
	c.functions[f] = fn
	for _, p := range f.Params {
		fn.params = append(fn.params, fn.local(p).slot)
	}
	if f.Value != nil {
		v := c.value(fn, f.Value)
		fn.value = &v
	}
	return fn
}

// local returns the place of a local.
func (f *function) local(l *core.Local) *local {
	at := f.locals[l]
	if at == nil {
		at = &local{slot: f.slots}
		f.slots++
		f.locals[l] = at
	}
	return at
}
