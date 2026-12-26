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
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/eval"
	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/value"
)

// Options says what to check.
type Options struct {
	// Init and Step are the names of the actions. `quint compile` calls them q::init and
	// q::step.
	Init, Step string
	// Invariants must be true in every state. The search ends after the level in which
	// one is false. They need full names, as in main::module::name. See ir.Spec.Given.
	Invariants []string
	// Observations are what some state should reach.
	Observations []string
	// Workers is how many goroutines search. 0 stands for one for each core.
	Workers int
	// MaxStates ends the search as soon as it finds more states. 0 stands for no limit. The
	// result then leaves out the level that the search was at. If a step in that level has
	// a mistake, it depends on chance whether Run returns that instead.
	MaxStates int

	// noSkip runs every branch in every state, for tests.
	noSkip bool
}

// Result is what a search found.
type Result struct {
	// States is the number of different states with at most Depth steps.
	States int
	// Depth is the number of steps to the farthest state.
	Depth int
	// Complete reports whether the search visited every state. Otherwise, an invariant
	// that is not in Violated may still be false somewhere.
	Complete bool
	// Violated has a shortest trace for each invariant that is false.
	Violated map[string]*Trace
	// Reached has a shortest trace for each observation that a state reached.
	Reached map[string]*Trace
	// Mistake is nil, or a mistake that evaluating a property ran into in the same level as
	// the violation, but not before it. The search did not look at every state after it, so
	// other invariants may be false in this level, too.
	Mistake *SpecError
}

// Trace is a run of a spec.
type Trace struct {
	Vars []string
	// States has the values of Vars in each state.
	States [][]value.Value
	// Steps has what led to each state: the actions with their arguments, and what nondet
	// chose. If a step can do so in more than one way, this is the first of them. It is nil for
	// a state if the context ended before goint found out.
	Steps [][]eval.Event
}

// SpecError is a mistake that shows only in a certain state, such as a read of a key that
// a map does not have. Run returns it for the first such state. If an invariant is false
// in an earlier one or in the same one, it is in the Result instead.
type SpecError struct {
	// Err has an *eval.Mistake inside, for errors.As, if goint could tell where the mistake is.
	Err error
	// Trace leads to the state. It is empty if the mistake is in the initial action.
	Trace *Trace
}

func (e *SpecError) Error() string {
	return fmt.Sprintf("after %d steps: %v", max(0, len(e.Trace.States)-1), e.Err)
}
func (e *SpecError) Unwrap() error { return e.Err }

type search struct {
	explaining
	model *eval.Model
	o     Options
	store *store
	// done has what each branch of the step ran on. It is nil for a branch that depends on
	// all variables.
	done []*done
	// workers stay the same during the search, since each keeps its memory.
	workers []*worker

	// found counts the states, for o.MaxStates.
	found atomic.Int64
	// full becomes true if there are too many.
	full atomic.Bool
	// stop makes the workers stop.
	stop atomic.Bool
}

type worker struct {
	*eval.Worker
	// These are memory for one state.
	state    eval.State
	row, key []uint32
}

// errFull says that the search found more than MaxStates.
var errFull = errors.New("too many states")

// Run searches all states of a spec. If the spec assumes something that is false, it returns
// an error.
func Run(ctx context.Context, spec *ir.Spec, o Options) (*Result, error) {
	s := &search{explaining: explaining{spec: spec}, o: o}
	for _, name := range slices.Concat([]string{o.Init, o.Step}, o.Invariants, o.Observations) {
		if err := spec.Find(name); err != nil {
			return nil, err
		}
		s.names = append(s.names, name)
	}
	for _, a := range spec.Assumptions {
		s.names = append(s.names, a.Def)
	}
	var err error
	if s.model, err = eval.Compile(spec, s.names...); err != nil {
		return nil, err
	}
	vars := len(s.model.Vars)
	s.store = newStore(vars)
	if o.Workers <= 0 {
		o.Workers = runtime.GOMAXPROCS(0)
	}
	for range o.Workers {
		s.workers = append(s.workers, &worker{
			Worker: s.model.Worker(&s.stop), state: make(eval.State, vars), row: make([]uint32, vars), key: make([]uint32, 0, vars+2),
		})
	}
	defer s.stopWith(ctx)()
	for _, a := range spec.Assumptions {
		// There is no state yet, so an assumption cannot read a variable.
		holds, err := s.workers[0].Holds(a.Def, nil)
		if err := s.stopped(ctx); err != nil {
			return nil, err
		}
		if err != nil {
			return nil, fmt.Errorf("the assumption %s: %w", a.What, s.explain(err, func(x *eval.Explainer) error { return x.Property(a.Def, nil) }))
		}
		if !holds {
			return nil, fmt.Errorf("the assumption %s is false", a.What)
		}
	}
	r, err := s.run(ctx)
	// This can take a while. It must not cost the search its time, so it comes last.
	s.explainTraces()
	return r, err
}

func (s *search) run(ctx context.Context) (*Result, error) {
	r := &Result{Violated: map[string]*Trace{}, Reached: map[string]*Trace{}}
	for i, b := range s.model.Branches(s.o.Init) {
		w := s.workers[0]
		err := w.Next(b, nil, s.adder(w, nil, nil, origin{parent: noRef, step: step{branch: uint32(i)}}))
		if err := s.stopped(ctx); err == errFull {
			return r, nil
		} else if err != nil {
			return nil, err
		}
		if err != nil {
			return nil, &SpecError{s.explainStep(err, s.o.Init, nil), &Trace{Vars: s.model.Vars}}
		}
	}
	branches := s.model.Branches(s.o.Step)
	for _, b := range branches {
		var d *done
		if len(b.Reads) < len(s.model.Vars) && !s.o.noSkip {
			d = newDone(b.Reads)
		}
		s.done = append(s.done, d)
	}
	level := s.store.next(1)
	if len(level) == 0 {
		return nil, errors.New("the initial action allows no state")
	}
	for depth := uint32(0); ; depth++ {
		r.States += len(level)
		r.Depth = int(depth)
		if err := s.properties(ctx, level, r); err != nil {
			return nil, err
		}
		if len(r.Violated) > 0 {
			return r, nil
		}
		at, err := s.each(ctx, level, func(w *worker, i int) error {
			row := s.store.row(level[i])
			for j, b := range branches {
				if s.done[j] != nil && s.done[j].before(row, depth, uint32(i), w.key) {
					continue
				}
				o := origin{parent: level[i], depth: depth + 1, step: step{from: uint32(i), branch: uint32(j)}}
				if err := w.Next(b, w.state, s.adder(w, w.state, row, o)); err != nil {
					return err
				}
			}
			return nil
		})
		if err == errFull {
			return r, nil
		}
		if err != nil && at == len(level) {
			return nil, err
		}
		if err != nil {
			t := s.trace(level[at])
			return nil, &SpecError{s.explainStep(err, s.o.Step, t.States[len(t.States)-1]), t}
		}
		if level = s.store.next(len(level)); len(level) == 0 {
			r.Complete = true
			return r, nil
		}
	}
}

// adder returns a function that adds the states after a state, which is nil for an initial
// action. o is the origin of the first one.
func (s *search) adder(w *worker, before eval.State, beforeRow []uint32, o origin) func(eval.State) {
	return func(st eval.State) {
		s.store.number(w.row, st, before, beforeRow)
		if s.store.add(w.row, o) && s.o.MaxStates > 0 && s.found.Add(1) > int64(s.o.MaxStates) {
			s.full.Store(true)
			s.stop.Store(true)
		}
		o.nth++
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
	if s.full.Load() {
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
				s.store.read(w.state, s.store.row(level[i]))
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
	property string
}

// properties evaluates the invariants and the open observations in each state of a level.
func (s *search) properties(ctx context.Context, level []ref, r *Result) error {
	type property struct {
		name  string
		want  bool
		found map[string]*Trace
		mu    sync.Mutex
		at    int
	}
	var ps []*property
	for _, name := range s.o.Invariants {
		ps = append(ps, &property{name: name, want: false, found: r.Violated, at: len(level)})
	}
	for _, name := range s.o.Observations {
		if r.Reached[name] == nil {
			ps = append(ps, &property{name: name, want: true, found: r.Reached, at: len(level)})
		}
	}
	at, err := s.each(ctx, level, func(w *worker, i int) error {
		var first error
		for _, p := range ps {
			got, err := w.Holds(p.name, w.state)
			if err != nil && first == nil {
				first = &failure{err, p.name}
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
			p.found[p.name] = s.trace(level[p.at])
		}
	}
	if err == nil {
		return nil
	}
	t := s.trace(level[at])
	f := err.(*failure)
	err = s.explain(f.error, func(x *eval.Explainer) error { return x.Property(f.property, t.States[len(t.States)-1]) })
	mistake := &SpecError{fmt.Errorf("%s: %w", f.property, err), t}
	if len(r.Violated) == 0 {
		return mistake
	}
	r.Mistake = mistake
	return nil
}
