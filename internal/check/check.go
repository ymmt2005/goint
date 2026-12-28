// Package check visits every state that a spec can reach.
//
// The search goes breadth first, one level after another, on all cores. It compares
// states in full, and not only by their hash. The result does not depend on the number
// of cores: the counts are the same, and so is each counterexample, which is a shortest one.
package check

import (
	"context"
	"errors"
	"fmt"
	"runtime"
	"runtime/metrics"
	"sync"
	"sync/atomic"
	"time"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// Options says what to check.
type Options struct {
	// Invariants must be true in every state. The search ends after the level in which one is false. They are numbers of conditions of the program.
	Invariants []int
	// Observations are what some state should reach.
	Observations []int
	// StopWhenReached ends the search after the level in which a state reaches one of them.
	StopWhenReached bool
	// Workers is how many goroutines search. 0 stands for one for each core.
	Workers int
	// MaxStates ends the search as soon as it finds more states. 0 stands for no limit. The search still looks at
	// those that it has found by then. Which ones these are depends on chance, except that all states with fewer steps
	// are among them. So a violation or a mistake in the last level may not show every time.
	MaxStates int
	// MaxHeap ends the search in the same way, after a garbage collection that leaves more bytes than this in use. 0
	// stands for no limit. MaxStates alone does not protect the memory, since states can grow. The search looks at this
	// when it finds a new state, so what a single evaluation needs has no limit.
	MaxHeap uint64
	// MaxSteps ends the search after the states with so many steps. 0 stands for no limit.
	MaxSteps int
	// Progress is nil, or called after each level with the number of states and steps so far.
	Progress func(states, steps int)

	// noSkip runs every branch in every state, and off switches off optimizations of package exec, for tests.
	noSkip bool
	off    exec.Optimization
}

// Result is what a search found.
type Result struct {
	// States is the number of different states with at most Depth steps. If the search ended at any Limit but StepsLimit, there
	// are more with Depth steps.
	States int
	// Depth is the number of steps to the farthest state.
	Depth int
	// Complete reports whether the search visited every state. Otherwise, an invariant
	// that is not in Violated may still be false somewhere.
	Complete bool
	// Limit is what ended the search before it was complete, if it was not a violation or an observation.
	Limit Limit
	// Stepped reports whether the step was possible after any state at all. Otherwise, only
	// the initial states were checked.
	Stepped bool
	// Violated has a shortest trace for each invariant that is false.
	Violated map[int]*Trace
	// Reached has a shortest trace for each observation that a state reached.
	Reached map[int]*Trace
	// Mistake is nil, or a mistake that evaluating a property ran into in the same level as
	// the violation, but not before it. The search did not look at every state after it, so
	// other invariants may be false in this level, too.
	Mistake *SpecError
}

// Limit is what can end a search early: one of the limits in Options, or StoreLimit.
type Limit int32

const (
	NoLimit Limit = iota
	StatesLimit
	HeapLimit
	StepsLimit
	// StoreLimit is the most states that goint can keep, whatever the options say: about four billion.
	StoreLimit
)

// Trace is a run of a spec.
type Trace struct {
	Vars []string
	// States has the values of Vars in each state.
	States [][]value.Value
	// Steps has what led to each state: the actions with their arguments, and what nondet
	// chose. If a step can do so in more than one way, this is the first of them. It is nil for
	// a state if the context ended before goint found out.
	Steps [][]exec.Event
	// Messages are those of q::debug. A search has none.
	Messages []exec.Message
}

// SpecError is a mistake that shows only in a certain state, such as a read of a key that
// a map does not have. Run returns it for the first such state. If an invariant is false
// in an earlier one or in the same one, it is in the Result instead.
type SpecError struct {
	// Property is the condition that the mistake is in, or 0 if it is in the initial action or the step.
	Property int
	// Err has an *exec.Mistake inside, for errors.As, if goint could tell where the mistake is.
	Err error
	// Trace leads to the state. It is empty if the mistake is in the initial action.
	Trace *Trace
}

func (e *SpecError) Error() string {
	in := ""
	if e.Property != 0 {
		in = fmt.Sprintf("condition %d: ", e.Property)
	}
	return fmt.Sprintf("after %d steps: %s%v", max(0, len(e.Trace.States)-1), in, e.Err)
}
func (e *SpecError) Unwrap() error { return e.Err }

type search struct {
	explaining
	model *exec.Model
	o     Options
	// init and step are the branches of these actions.
	init, step []*exec.Branch
	store      *store
	// done has what the branches of the step ran on, except for those that depend on all
	// variables.
	done []*done
	// workers stay the same during the search, since each keeps its memory.
	workers []*worker

	// found counts the states, for o.MaxStates.
	found atomic.Int64
	// heavy becomes true if the heap has more than o.MaxHeap. The next new state ends the search then, or the next step if the search keeps them.
	heavy atomic.Bool
	// limit is the Limit that ended the search.
	limit atomic.Int32
	// stop makes the workers stop.
	stop atomic.Bool

	// The rest is for Visit. graph says that it needs the steps, visited has all states, and initial is how many of them are initial.
	graph   bool
	visited []ref
	initial int
}

type worker struct {
	*exec.Worker
	// These are memory for one state.
	state exec.State
	// row is the row of the state, and next that of a state after it.
	row, next, key []uint32
	// add adds a state that comes from before, which parent is the place of, with a step. They are not arguments, since a function for each
	// branch of each state would need memory.
	add    func(exec.State)
	before exec.State
	parent ref
	step   step
	// skip says which branches of the step need not run on the state.
	skip []bool
	// ran counts how often each branch of the step ran, for tests.
	ran []int
	// stepped is true if a step was possible.
	stepped bool
	// taken has the steps that the worker took, for Visit.
	taken []taken
}

// Init and Step are the conditions of a program that are its initial action and its step.
const Init, Step = 0, 1

// errFull says that the search must not add more states.
var errFull = errors.New("too many states, or too large ones")

// Run searches all states of a program. Its conditions are the initial action, the step, and then the properties. If the spec assumes something that is false, it returns an error.
func Run(ctx context.Context, p *core.Program, o Options) (*Result, error) {
	_, r, err := runSearch(ctx, p, o, false)
	return r, err
}

func runSearch(ctx context.Context, p *core.Program, o Options, graph bool) (*search, *Result, error) {
	s := &search{explaining: explaining{program: p, off: o.off}, o: o, graph: graph}
	var err error
	if s.model, err = exec.New(p, exec.Options{Off: o.off}); err != nil {
		return nil, nil, err
	}
	vars := len(s.model.Vars)
	s.init, s.step = s.model.Branches(Init), s.model.Branches(Step)
	s.store = newStore(vars, max(len(s.init), len(s.step)))
	if o.Workers <= 0 {
		o.Workers = runtime.GOMAXPROCS(0)
	}
	for range o.Workers {
		s.workers = append(s.workers, &worker{
			Worker: s.model.Worker(&s.stop), state: make(exec.State, vars),
			row: make([]uint32, vars), next: make([]uint32, vars), key: make([]uint32, 0, vars),
		})
	}
	for _, w := range s.workers {
		w.add = s.adder(w)
	}
	defer s.stopWith(ctx)()
	if o.MaxHeap > 0 {
		defer WatchHeap(o.MaxHeap, &s.heavy)()
	}
	if err := s.assumptions(ctx); err != nil {
		return nil, nil, err
	}
	r, err := s.run(ctx)
	// This can take a while. It must not cost the search its time, so it comes last.
	s.explainTraces()
	return s, r, err
}

// Assumptions returns an error if the spec assumes something that is false. Run does this itself.
func Assumptions(ctx context.Context, p *core.Program) error {
	if len(p.Assumptions) == 0 {
		return nil
	}
	_, err := Value(ctx, &core.Program{Vars: p.Vars, Assumptions: p.Assumptions})
	return err
}

// Value returns the value of a program with one condition, which can have any type. It must not read a variable. If the spec assumes something that is false, it returns an error. Without a
// condition, there is only this error.
func Value(ctx context.Context, p *core.Program) (value.Value, error) {
	s := &search{explaining: explaining{program: p}}
	var err error
	if s.model, err = exec.New(p, exec.Options{}); err != nil {
		return nil, err
	}
	w := s.model.Worker(&s.stop)
	s.workers = []*worker{{Worker: w}}
	defer s.stopWith(ctx)()
	if err := s.assumptions(ctx); err != nil || len(p.Conditions) == 0 {
		return nil, err
	}
	// Reading a variable is a mistake, since none has a value.
	none := make(exec.State, len(p.Vars))
	v, err := w.Eval(0, none)
	if err := s.stopped(ctx); err != nil {
		return nil, err
	}
	if err != nil {
		return nil, s.explain(err, func(x *exec.Explainer) error { return x.Property(0, none) })
	}
	return v, nil
}

func (s *search) assumptions(ctx context.Context) error {
	for i, a := range s.program.Assumptions {
		// There is no state yet, so an assumption cannot read a variable.
		holds, err := s.workers[0].Assumption(i)
		if err := s.stopped(ctx); err != nil {
			return err
		}
		if err != nil {
			return fmt.Errorf("the assumption %s: %w", a.Name, s.explain(err, func(x *exec.Explainer) error { return x.Assumption(i) }))
		}
		if !holds {
			return fmt.Errorf("the assumption %s is false", a.Name)
		}
	}
	return nil
}

func (s *search) run(ctx context.Context) (*Result, error) {
	r := &Result{Violated: map[int]*Trace{}, Reached: map[int]*Trace{}}
	for i, b := range s.init {
		w := s.workers[0]
		w.from(nil, noRef, step{branch: uint32(i)})
		err := w.Next(b, nil, w.add)
		if err := s.stopped(ctx); err == errFull {
			return s.last(ctx, nil, r)
		} else if err != nil {
			return nil, err
		}
		if err != nil {
			return nil, &SpecError{Err: s.explainStep(err, Init, nil), Trace: &Trace{Vars: s.model.Vars}}
		}
	}
	// A graph needs the steps of every state.
	if !s.o.noSkip && !s.graph {
		s.done = doneOf(s.store, s.step)
	}
	for _, w := range s.workers {
		w.skip, w.ran = make([]bool, len(s.step)), make([]int, len(s.step))
	}
	level := s.store.next(nil)
	if len(level) == 0 {
		return nil, errors.New("the initial action allows no state")
	}
	s.initial = len(level)
	for depth := 0; ; depth++ {
		r.States += len(level)
		r.Depth = depth
		if s.graph {
			s.visited = append(s.visited, level...)
		}
		if err := s.properties(ctx, level, r); err != nil {
			return nil, err
		}
		if len(r.Violated) > 0 || s.o.StopWhenReached && len(r.Reached) > 0 {
			return r, nil
		}
		if s.o.Progress != nil {
			s.o.Progress(r.States, r.Depth)
		}
		if s.o.MaxSteps > 0 && r.Depth >= s.o.MaxSteps {
			r.Limit = StepsLimit
			return r, nil
		}
		at, err := s.each(ctx, level, func(w *worker, i int) error {
			clear(w.skip)
			for _, d := range s.done {
				if d.before(level[i], w.row, uint32(i), w.key) {
					for _, j := range d.branches {
						w.skip[j] = true
					}
				}
			}
			for j, b := range s.step {
				if w.skip[j] {
					continue
				}
				w.ran[j]++
				w.from(w.state, level[i], step{from: uint32(i), branch: uint32(j)})
				if err := w.Next(b, w.state, w.add); err != nil {
					return err
				}
			}
			return nil
		})
		for _, w := range s.workers {
			r.Stepped = r.Stepped || w.stepped
		}
		if err == errFull {
			r.Depth++
			return s.last(ctx, level, r)
		}
		if err != nil && at == len(level) {
			return nil, err
		}
		if err != nil {
			t := s.trace(level[at])
			return nil, &SpecError{Err: s.explainStep(err, Step, t.States[len(t.States)-1]), Trace: t}
		}
		for _, d := range s.done {
			d.next()
		}
		if level = s.store.next(level); len(level) == 0 {
			r.Complete = true
			return r, nil
		}
	}
}

// last looks at the states that a full search has found, but not looked at. before is the level before, or nil if they are
// initial states.
func (s *search) last(ctx context.Context, before []ref, r *Result) (*Result, error) {
	r.Limit = Limit(s.limit.Swap(int32(NoLimit)))
	s.stop.Store(false)
	if ctx.Err() != nil {
		// The context may have set stop just before.
		return nil, ctx.Err()
	}
	level := s.store.next(before)
	if len(level) == 0 {
		// With a graph, the steps alone can reach the limit.
		return r, nil
	}
	r.States += len(level)
	if err := s.properties(ctx, level, r); err != nil {
		return nil, err
	}
	return r, nil
}

// from sets where the next states that the worker adds come from: a state, which is nil and noRef for an initial action, and the step to the first one.
func (w *worker) from(before exec.State, parent ref, st step) {
	w.before, w.parent, w.step = before, parent, st
}

// adder returns the function of a worker that adds a state.
func (s *search) adder(w *worker) func(exec.State) {
	return func(next exec.State) {
		w.stepped = w.stepped || w.before != nil
		s.store.number(w.next, next, w.before, w.row)
		at, isNew := s.store.add(w.next, w.step)
		if at == noRef {
			s.end(StoreLimit)
			return
		}
		if s.graph && w.before != nil {
			w.taken = append(w.taken, taken{w.parent, at})
		}
		if isNew && s.o.MaxStates > 0 && s.found.Add(1) > int64(s.o.MaxStates) {
			s.end(StatesLimit)
		}
		// Every step needs memory if it stays.
		if (isNew || s.graph) && s.heavy.Load() {
			s.end(HeapLimit)
		}
		w.step.nth++
	}
}

// end makes the workers stop at a limit. The first one counts.
func (s *search) end(l Limit) {
	s.limit.CompareAndSwap(int32(NoLimit), int32(l))
	s.stop.Store(true)
}

// WatchHeap sets heavy when the heap has more than so many bytes. The result ends that, and waits for it: heavy can be part of something large, which would stay in
// memory until then.
func WatchHeap(most uint64, heavy *atomic.Bool) (stop func()) {
	live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	over := func() bool {
		metrics.Read(live)
		return live[0].Value.Uint64() > most
	}
	look := func() bool {
		if !over() {
			return false
		}
		// This is what the last collection found. Some of it can be garbage now, and what the program allocated during the collection counts as well.
		// A second look is wrong less often, but still can be, since the program goes on.
		if runtime.GC(); !over() {
			return false
		}
		heavy.Store(true)
		return true
	}
	if look() {
		return func() {}
	}
	done := make(chan struct{})
	var wg sync.WaitGroup
	wg.Go(func() {
		t := time.NewTicker(10 * time.Millisecond)
		defer t.Stop()
		for {
			select {
			case <-done:
				return
			case <-t.C:
				if look() {
					return
				}
			}
		}
	})
	return func() {
		close(done)
		wg.Wait()
	}
}

// stopWith makes the search stop when the context ends, and what follows it as well. The result
// ends that.
func (s *search) stopWith(ctx context.Context) func() bool {
	return context.AfterFunc(ctx, func() {
		s.stop.Store(true)
		s.late.Store(true)
	})
}

// stopped returns why the workers had to stop, if they had to.
func (s *search) stopped(ctx context.Context) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if Limit(s.limit.Load()) != NoLimit {
		return errFull
	}
	return nil
}

// each calls f for each state of a level, on all workers, with the state in w.state. If f
// fails for some, it returns the first of these and its error.
func (s *search) each(ctx context.Context, level []ref, f func(w *worker, i int) error) (at int, err error) {
	const chunk = 16
	var next atomic.Int64
	var mu sync.Mutex
	at = len(level)
	work := func(w *worker) {
		for !s.stop.Load() {
			end := int(next.Add(chunk))
			if end-chunk >= len(level) {
				return
			}
			for i := end - chunk; i < min(end, len(level)) && !s.stop.Load(); i++ {
				s.store.read(level[i], w.state, w.row)
				if e := f(w, i); e != nil {
					mu.Lock()
					if i < at {
						at, err = i, e
					}
					mu.Unlock()
					// The chunks before this one still run, since one may fail earlier.
					next.Store(int64(len(level)))
					return
				}
			}
		}
	}
	workers := s.workers[:min(len(s.workers), (len(level)+chunk-1)/chunk)]
	var wg sync.WaitGroup
	for _, w := range workers[1:] {
		wg.Go(func() { work(w) })
	}
	work(workers[0])
	wg.Wait()
	if err := s.stopped(ctx); err != nil {
		return len(level), err
	}
	return at, err
}

// failure is an error of a property.
type failure struct {
	error
	property int
}

// properties evaluates the invariants and the open observations in each state of a level.
func (s *search) properties(ctx context.Context, level []ref, r *Result) error {
	type property struct {
		condition int
		want      bool
		found     map[int]*Trace
		mu        sync.Mutex
		at        int
	}
	var ps []*property
	for _, c := range s.o.Invariants {
		ps = append(ps, &property{condition: c, want: false, found: r.Violated, at: len(level)})
	}
	for _, c := range s.o.Observations {
		if r.Reached[c] == nil {
			ps = append(ps, &property{condition: c, want: true, found: r.Reached, at: len(level)})
		}
	}
	at, err := s.each(ctx, level, func(w *worker, i int) error {
		var first error
		for _, p := range ps {
			got, err := w.Holds(p.condition, w.state)
			if err != nil && first == nil {
				first = &failure{err, p.condition}
			}
			if err == nil && got == p.want {
				p.mu.Lock()
				p.at = min(p.at, i)
				p.mu.Unlock()
			}
		}
		return first
	})
	if err != nil && at == len(level) {
		return err
	}
	for _, p := range ps {
		// Whether a state after the one with the error counted depends on the workers.
		if p.at <= at && p.at < len(level) {
			p.found[p.condition] = s.trace(level[p.at])
		}
	}
	if err == nil {
		return nil
	}
	t := s.trace(level[at])
	f := err.(*failure)
	err = s.explain(f.error, func(x *exec.Explainer) error { return x.Property(f.property, t.States[len(t.States)-1]) })
	mistake := &SpecError{Property: f.property, Err: err, Trace: t}
	if len(r.Violated) == 0 {
		return mistake
	}
	r.Mistake = mistake
	return nil
}
