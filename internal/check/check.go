// Package check visits every state that a spec can reach.
//
// The search goes breadth first, one level after another, on all cores. It compares
// states in full, and not only by their hash. The result does not depend on the number
// of cores: the counts are the same, and so is each counterexample, which is a shortest one.
// Only a limit on states or memory leaves it to chance what the search finds last, and by which way.
// So does a mistake in a step, if the search needs more than a second for the rest of the level.
//
// All that the search remembers is in tables of sorted rows: the states, and for branches of
// the step that read only some variables, the values that they ran on. It does not note how it
// found a state. If it needs the way to one, it goes back level by level, see trace.go.
//
// An [ok] for a temporal property counts on graph.go to have every state and every step, and on temporal.go to evaluate the conditions. Package temporal checks the rest.
package check

import (
	"context"
	"errors"
	"fmt"
	"math"
	"runtime"
	"runtime/metrics"
	"slices"
	"sort"
	"sync"
	"sync/atomic"
	"time"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/temporal"
	temporalsearch "github.com/ymmt2005/goint/internal/temporal/search"
	"github.com/ymmt2005/goint/internal/value"
)

// Options says what to check.
type Options struct {
	// Invariants must be true in every state. The search ends after the level in which one is false. They are numbers of conditions of the program.
	Invariants []int
	// Observations are what some state should reach.
	Observations []int
	// Temporal are the conditions that are temporal properties. Run decides them when the search has found all states, and no invariant is false. Visit does not look at them.
	Temporal []int
	// StopWhenReached ends the search after the level in which a state reaches one of them.
	StopWhenReached bool
	// Workers is how many goroutines search. 0 stands for one for each core.
	Workers int
	// MaxStates ends the search soon after it finds more states. 0 stands for no limit. The search still looks at
	// those that it has found by then. Which ones these are depends on chance, except that all states with fewer steps
	// are among them. So a violation or a mistake in the last level may not show every time, or with another way that is as short.
	MaxStates int
	// MaxHeap ends the search in the same way, after a garbage collection that leaves more bytes than this in use. 0
	// stands for no limit. MaxStates alone does not protect the memory, since states can grow. The search looks at this
	// when it finds a new state, so what a single evaluation needs has no limit.
	MaxHeap uint64
	// SharedHeap says that others need memory at the same time, and that Run gets called again without them if it ends at MaxHeap. Then this limit says nothing about a temporal property, so Run ends there at once, and leaves the other ways to decide it to the next call.
	SharedHeap bool
	// MaxSteps ends the search after the states with so many steps. 0 stands for no limit.
	MaxSteps int
	// Calls makes Visit note the call of each step, which takes several times as long. See Graph.Steps. It is the name of the action of a step that calls none. If it is empty, Visit notes nothing.
	Calls string
	// Progress is nil, or called after each level with the number of states and steps so far.
	Progress func(states, steps int)

	// noSkip runs every branch in every state, and off switches off optimizations of package exec, for tests.
	noSkip bool
	// traceReached finds a trace for each observation without StopWhenReached.
	traceReached bool
	off          exec.Optimization
}

// Result is what a search found.
type Result struct {
	// Initial is how many initial states there are.
	Initial int
	// States is the number of different states with at most Depth steps. If the search ended at any Limit but StepsLimit, there
	// are more with Depth steps.
	States int
	// Depth is the number of steps to the farthest state.
	Depth int
	// Complete reports whether the search visited every state. Otherwise, an invariant
	// that is not in Violated may still be false somewhere.
	Complete bool
	// Limit is what ended the search, if it was not a violation or an observation. If Complete is true, all that it left open are temporal properties.
	Limit Limit
	// Stepped reports whether the step was possible after any state at all. Otherwise, only
	// the initial states were checked.
	Stepped bool
	// Violated has a shortest trace for each invariant that is false.
	Violated map[int]*Trace
	// Temporal has the answers for the temporal properties. One for which the memory was not enough has none, and if the search is not Complete, no one has.
	Temporal map[int]*Answer
	// Reached has a trace for each observation that a state reached. It is a shortest one if StopWhenReached is set, and
	// empty otherwise.
	Reached map[int]*Trace
	// Mistake is nil, or a mistake that evaluating another invariant or an observation ran into, in the same level as
	// the violation.
	Mistake *SpecError
}

// Answer is what goint finds out about a temporal property. It holds if there is neither a violation nor a mistake.
type Answer struct {
	// Violated is a behavior that breaks it, with a Loop. It is not always a shortest one.
	Violated *Trace
	// Mistake is why there is no answer. This can be a mistake in the spec, or that the property is too large.
	Mistake *SpecError
	// Unfair is there if the property holds, but assumes a fairness that no behavior meets after some state. So it says nothing of what leads there. The trace goes to a nearest state of these.
	Unfair *Trace
	// Unclear is true if the property holds, but a limit came before goint could find out whether it is Unfair.
	Unclear bool
	// Limit is HeapLimit if this was the limit. With NoLimit, the question is too large, and no option can change that.
	Limit Limit
}

// Limit is what can end a search early: one of the limits in Options, or StoreLimit.
type Limit int32

const (
	NoLimit Limit = iota
	StatesLimit
	HeapLimit
	StepsLimit
	// StoreLimit is the most values that a variable can have in all states together, whatever the options say: about four billion.
	StoreLimit
)

// Trace is a run of a spec.
type Trace struct {
	Vars []string
	// States has the values of Vars in each state.
	States [][]value.Value
	// Steps has what led to each state: the actions with their arguments, and what nondet
	// chose. If a step can do so in more than one way, this is the first of them, unless a limit
	// on states or memory ended the search in the last level. It is nil for
	// a state if the context ended before goint found out. In a trace with a Loop, it is also nil if nothing happens.
	Steps [][]exec.Event
	// Loop is there if the trace goes on forever.
	Loop *Loop
	// Messages are those of q::debug. A search has none.
	Messages []exec.Message
}

// Loop is how a trace goes on after its last state.
type Loop struct {
	// Back is the place of the state to which it goes, and so on.
	Back int
	// Step is what leads there, or nil if nothing happens.
	Step []exec.Event
}

// SpecError is a mistake that shows only in a certain state, such as a read of a key that
// a map does not have. Run returns it for one of the first states with a mistake. If an invariant is false
// after the same number of steps, or if it is in a temporal property, it is in the Result instead.
type SpecError struct {
	// Property is the condition that the mistake is in, or 0 if it is in the initial action or the step.
	Property int
	// Err has an *exec.Mistake inside, for errors.As, if goint could tell where the mistake is.
	Err error
	// Trace leads to the state. It is empty if the mistake is in the initial action, or in a part of a temporal property that belongs to no state.
	Trace *Trace
}

func (e *SpecError) Error() string {
	// Without this, fmt would recover from the fault. On Windows, even that can crash Go: https://go.dev/issue/81238
	if e == nil {
		return "<nil>"
	}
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
	vars       variables
	states     *table
	// initial is how many of the states are initial ones.
	initial int
	groups  []*group
	// groupOf has the group of each branch of the step.
	groupOf []*group
	// looks counts how often a trace looked whether a group had run before, for tests.
	looks int
	// workers stay the same during the search, since each keeps its memory.
	workers []*worker

	// heavy becomes true if the heap has more than o.MaxHeap. The next new state ends the search then, or the next step if a graph keeps them.
	heavy atomic.Bool
	// unwatch ends what sets heavy.
	unwatch func()
	// heap is for the large blocks of memory. Only one goroutine asks for them.
	heap heap
	// ask is there for tests. Whoever asks whether to stop calls it before.
	ask func(bytes int)
	// limit is the Limit that ended the search.
	limit atomic.Int32
	// broken and unfair are DecideAgain and Unfair of temporalsearch. A test can have others, since fairness that is too large needs GBs of memory.
	broken func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again temporalsearch.Again) (*temporal.Loop, error)
	unfair func(g *temporal.Graph, fairness *temporal.Formula, stop temporal.Stop) ([]uint32, error)
	// stop makes the workers stop.
	stop atomic.Bool
	// failed becomes true at the first mistake in a step that a worker runs into.
	failed atomic.Bool
	// at is where the search is in a level. unfinished is the level that it was about to find when it came to a limit, or 0.
	at         pass
	unfinished int
}

// pass is the last group that the search has begun to run in a level, and the rows on which it runs. All groups before it have run on the whole level.
type pass struct {
	group int
	rows  []*run
}

// group is those branches of the step that read the same variables.
//
// Many variables only record something for the invariants, and no step reads them. States
// that differ in nothing else have the same next states, so the search needs to run the
// branches only once for the same values of the others.
type group struct {
	// branches has the places of the branches in the step.
	branches []int
	// ran has the values that they ran on. It is nil if they read all variables, since two states always differ in one of them.
	ran *table
}

// table returns the table whose rows the branches run on.
func (g *group) table(s *search) *table {
	if g.ran != nil {
		return g.ran
	}
	return s.states
}

type worker struct {
	*exec.Worker
	tool
	number int
	// state and row are the state that the worker looks at, and its numbers. If the table has only some of the variables, the others are those of an earlier state.
	state exec.State
	row   []uint32
	// next is the row of a state after it.
	next []uint32
	// add adds a state after it.
	add func(exec.State)
	// found and key are for the ways to the ends of traces.
	found []bool
	key   []uint64
	// ran counts how often each branch of the step ran, for tests.
	ran []int
	// stepped is true if a step was possible.
	stepped bool
}

// Init and Step are the conditions of a program that are its initial action and its step.
const Init, Step = 0, 1

// errFull says that the search must not add more states.
var errFull = errors.New("too many states, or too large ones")

// Run searches all states of a program. Its conditions are the initial action, the step, and then the properties. If the spec assumes something that is false, it returns an error.
func Run(ctx context.Context, p *core.Program, o Options) (*Result, error) {
	_, r, err := runSearch(ctx, p, o, func(s *search, r *Result) error { return s.temporal(ctx, r) })
	return r, err
}

// runSearch searches all states. If the search is complete, it calls then, which can still end at a limit.
func runSearch(ctx context.Context, p *core.Program, o Options, then func(s *search, r *Result) error) (*search, *Result, error) {
	s := &search{explaining: explaining{program: p, off: o.off}, o: o, broken: temporalsearch.DecideAgain, unfair: temporalsearch.Unfair}
	var err error
	if s.model, err = exec.New(p, exec.Options{Off: o.off}); err != nil {
		return nil, nil, err
	}
	vars := len(s.model.Vars)
	s.init, s.step = s.model.Branches(Init), s.model.Branches(Step)
	s.vars = make(variables, vars)
	if o.Workers <= 0 {
		o.Workers = runtime.GOMAXPROCS(0)
	}
	for i := range o.Workers {
		s.workers = append(s.workers, &worker{
			number: i, Worker: s.model.Worker(&s.stop), state: make(exec.State, vars),
			row: make([]uint32, vars), next: make([]uint32, vars), ran: make([]int, len(s.step)),
		})
	}
	for _, w := range s.workers {
		w.add = s.adder(w)
	}
	s.makeTables()
	defer s.stopWith(ctx)()
	if err := s.assumptions(ctx); err != nil {
		return nil, nil, err
	}
	r, err := s.watched(func() (*Result, error) {
		r, err := s.run(ctx)
		if err == nil && r.Complete && then != nil {
			if err = then(s, r); err == errFull {
				r.Limit = Limit(s.limit.Load())
				err = s.resume(ctx)
			}
		}
		return r, err
	})
	// This can take a while, so it happens only once, for all traces together.
	if err := s.findTraces(ctx); err != nil {
		return nil, nil, err
	}
	return s, r, err
}

// watched runs a function with the limit on the memory. What comes after it only shows what is already known. That needs little memory, and must not end at the limit.
func (s *search) watched(f func() (*Result, error)) (*Result, error) {
	s.watch()
	defer s.rest()
	return f()
}

func (s *search) watch() {
	if s.o.MaxHeap > 0 {
		s.unwatch = WatchHeap(s.o.MaxHeap, &s.heavy)
	}
}

// rest is the opposite of watch.
func (s *search) rest() {
	if s.unwatch != nil {
		s.unwatch()
		s.unwatch = nil
	}
	s.heavy.Store(false)
}

func (s *search) makeTables() {
	var tools []*tool
	for _, w := range s.workers {
		tools = append(tools, &w.tool)
	}
	vars := len(s.vars)
	all := make([]int, vars)
	for i := range all {
		all[i] = i
	}
	s.states = newTable(tools, all, vars)
	s.states.look = s.o.MaxStates
	for i, b := range s.step {
		reads := b.Reads
		if s.o.noSkip {
			reads = all
		}
		at := slices.IndexFunc(s.groups, func(g *group) bool {
			columns := all
			if g.ran != nil {
				columns = g.ran.reads
			}
			return slices.Equal(columns, reads)
		})
		if at < 0 {
			at = len(s.groups)
			g := &group{}
			if len(reads) < vars {
				g.ran = newTable(tools, reads, vars)
			}
			s.groups = append(s.groups, g)
		}
		s.groups[at].branches = append(s.groups[at].branches, i)
		s.groupOf = append(s.groupOf, s.groups[at])
	}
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
	r := &Result{Violated: map[int]*Trace{}, Reached: map[int]*Trace{}, Temporal: map[int]*Answer{}}
	w := s.workers[0]
	for i, b := range s.init {
		err := w.Next(b, nil, w.add)
		if err := s.stopped(ctx); err == errFull {
			return s.last(ctx, r)
		} else if err != nil {
			return nil, err
		}
		if err != nil {
			return nil, &SpecError{Err: s.explainStep(err, Init, i, nil), Trace: &Trace{Vars: s.model.Vars}}
		}
	}
	w.stepped = false
	s.flush(0)
	if s.initial = s.states.n; s.initial == 0 {
		return nil, errors.New("the initial action allows no state")
	}
	r.Initial = s.initial
	for depth := 0; ; depth++ {
		if s.stopped(ctx) == errFull {
			r.Depth = depth
			return s.last(ctx, r)
		}
		r.States, r.Depth = s.states.n, depth
		// The rows need not stay in memory.
		s.at = pass{}
		level := s.states.take()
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
		err := s.steps(ctx, level, uint32(depth))
		for _, w := range s.workers {
			r.Stepped = r.Stepped || w.stepped
		}
		if err == errFull {
			r.Depth++
			return s.last(ctx, r)
		}
		if err != nil {
			return nil, err
		}
		if len(s.states.fresh) == 0 {
			r.Complete = true
			return r, nil
		}
	}
}

// last looks at the states that a full search has found, but not looked at. They are r.Depth steps away.
func (s *search) last(ctx context.Context, r *Result) (*Result, error) {
	s.unfinished = r.Depth
	s.states.flush(uint32(r.Depth))
	r.Limit = Limit(s.limit.Load())
	if err := s.resume(ctx); err != nil {
		return nil, err
	}
	level := s.states.rest()
	if len(level) == 0 {
		// All that it has found last are states that it knew.
		r.Depth = max(0, r.Depth-1)
	}
	r.States = s.states.n
	if err := s.properties(ctx, level, r); err != nil {
		return nil, err
	}
	return r, nil
}

// afterMistake is how long a search goes on after a mistake in a step. Only tests change it.
var afterMistake = time.Second

// steps finds the states after those of a level. After a mistake, it goes on with the rest of the level, since it depends on the workers which one comes first. But
// nobody wants to wait long for a mistake that goint knows already, and a step may have no end, with or without next states. So it does this only for a while.
func (s *search) steps(ctx context.Context, level []*run, depth uint32) error {
	mistakes := make([]*table, len(s.groups))
	over := make(chan struct{})
	enough := time.AfterFunc(math.MaxInt64, func() {
		s.end(StatesLimit)
		close(over)
	})
	err := s.passes(ctx, level, depth, mistakes, func() {
		if s.failed.CompareAndSwap(false, true) {
			enough.Reset(afterMistake)
		}
	})
	if !enough.Stop() {
		// It has begun, and could still end the search for the trace.
		<-over
	}
	if ctx.Err() == nil && s.failed.Load() {
		return s.mistake(ctx, level, depth, mistakes)
	}
	return err
}

// passes runs each group on a level. mistakes gets the rows on which one of its branches runs into a mistake, if there are any. It calls failed with each mistake.
func (s *search) passes(ctx context.Context, level []*run, depth uint32, mistakes []*table, failed func()) error {
	for i, g := range s.groups {
		t, rows := g.table(s), level
		if g.ran != nil {
			// What is left of the level without the values that the branches ran on already.
			for c := s.cursor(level); !c.over(); t.flush(depth) {
				if err := s.each(ctx, s.states, c, &t.full, func(w *worker) error { t.add(w.number, w.row); return nil }); err != nil {
					return err
				}
			}
			rows = t.take()
		}
		s.at = pass{i, rows}
		addMistake, found := collector(t)
		for c := s.cursor(rows); !c.over(); {
			err := s.each(ctx, t, c, &s.states.full, func(w *worker) error {
				for _, j := range g.branches {
					w.ran[j]++
					if err := w.Next(s.step[j], w.state, w.add); err == exec.ErrStopped {
						return err
					} else if err != nil {
						addMistake(w)
						failed()
						return nil
					}
				}
				return nil
			})
			mistakes[i] = found()
			if err != nil {
				return err
			}
			if s.states.full.Load() {
				s.flush(depth + 1)
			}
		}
	}
	s.flush(depth + 1)
	return s.stopped(ctx)
}

// mistake returns the first mistake that a step runs into, from what passes found. It runs only branches that came to their end or to a mistake, since others may have no end.
func (s *search) mistake(ctx context.Context, level []*run, depth uint32, mistakes []*table) error {
	// If there was a limit, such as the one that afterMistake sets, it does not matter any more.
	s.states.flush(depth + 1)
	if err := s.resume(ctx); err != nil {
		return err
	}
	keys := make([][]uint64, len(s.groups))
	for i, g := range s.groups {
		if mistakes[i] != nil {
			keys[i] = g.table(s).sortedKeys(s.again(g.table(s), mistakes[i]))
		}
	}
	// failed calls f with each group that runs into a mistake in a state.
	failed := func(row []uint32, f func(g *group)) {
		for i, g := range s.groups {
			if len(keys[i]) > 0 {
				shape := g.table(s).shape
				key := make([]uint64, shape.words)
				if shape.pack(key, row); hasKey(keys[i], key) {
					f(g)
				}
			}
		}
	}
	add, states := collector(s.states)
	if err := s.each(ctx, s.states, s.cursor(level), nil, func(w *worker) error {
		some := false
		if failed(w.row, func(*group) { some = true }); some {
			add(w)
		}
		return nil
	}); err != nil {
		return err
	}
	e := &SpecError{}
	e.Trace = s.trace(states(), int(depth), func(state exec.State) {
		row := make([]uint32, len(s.vars))
		s.vars.find(row, state, nil, nil)
		first, mistake := len(s.step), error(nil)
		failed(row, func(g *group) {
			for _, j := range g.branches {
				if err := s.workers[0].Next(s.step[j], state, func(exec.State) {}); err != nil {
					if j < first {
						first, mistake = j, err
					}
					return
				}
			}
		})
		if mistake == nil {
			panic("goint: a mistake does not come up again")
		}
		e.Err = s.explainStep(mistake, Step, first, state)
	})
	return e
}

// adder returns a function that adds the states after the one that a worker looks at.
func (s *search) adder(w *worker) func(exec.State) {
	return func(next exec.State) {
		w.stepped = true
		if !s.vars.number(w.next, next, w.state, w.row) {
			s.end(StoreLimit)
			return
		}
		// A single step can lead to so many states.
		if n := s.states.add(w.number, w.next); s.o.MaxStates > 0 && n > s.o.MaxStates {
			s.end(StatesLimit)
		}
		if s.heavy.Load() {
			s.end(HeapLimit)
		}
	}
}

// flush counts the states that the search has found. They are so many steps away.
func (s *search) flush(depth uint32) {
	if s.states.flush(depth); s.o.MaxStates > 0 && s.states.n > s.o.MaxStates {
		s.end(StatesLimit)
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
	h := heap{most: most}
	look := func() bool {
		if !h.tooMuch(0) {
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

// heap is for questions about its size. new counts the large blocks that somebody has asked for since the collection with the number last, which has not seen them. block is the latest of them.
type heap struct {
	most             uint64
	new, block, last uint64
}

// tooMuch reports whether the heap would have more than most bytes with a block of some more. If not, the caller allocates it.
func (h *heap) tooMuch(more uint64) bool {
	now := []metrics.Sample{{Name: "/gc/heap/live:bytes"}, {Name: "/gc/cycles/total:gc-cycles"}}
	over := func() bool {
		metrics.Read(now)
		if n := now[1].Value.Uint64(); n != h.last {
			// A collection can end after the answer and before the caller has its block. So it may not have seen this one.
			h.new, h.last = h.block, n
		}
		return now[0].Value.Uint64()+h.new+more > h.most
	}
	if !over() {
		h.add(more)
		return false
	}
	// This is what the last collection found. Some of it can be garbage now, and what the program allocated during the collection counts as well.
	// A second look is wrong less often, but still can be, since the program goes on.
	runtime.GC()
	// This has seen all blocks.
	h.block = 0
	if over() {
		return true
	}
	h.add(more)
	return false
}

// add notes that the caller allocates a block now.
func (h *heap) add(block uint64) {
	if h.new += block; block > 0 {
		h.block = block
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

// halted reports whether to stop now. Everything that can take long and does not evaluate the spec asks this again and again.
func (s *search) halted() bool {
	if s.ask != nil {
		s.ask(0)
	}
	if s.heavy.Load() {
		s.end(HeapLimit)
	}
	return s.stop.Load()
}

// noRoom ends the search if a large block of memory would be too much. Its size is 0 if there is none.
func (s *search) noRoom(bytes int) {
	if s.ask != nil {
		s.ask(bytes)
	}
	if s.heap.most = s.o.MaxHeap; bytes > 0 && s.o.MaxHeap > 0 && s.heap.tooMuch(uint64(bytes)) {
		s.end(HeapLimit)
	}
}

// resume lets the search go on after a limit, for what does not end there. The error is that of the context, which may have set stop just before.
func (s *search) resume(ctx context.Context) error {
	s.limit.Store(int32(NoLimit))
	s.stop.Store(false)
	if ctx.Err() != nil {
		s.stop.Store(true)
	}
	return ctx.Err()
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

// cursor goes through rows, some at a time, for all workers together. A worker that has to stop in between keeps the rest.
type cursor struct {
	pieces []*sorted
	// chunks has the number of the first chunk of each piece, and of the end.
	chunks []int
	next   atomic.Int64
	// size is how many rows are in a chunk.
	size int
	// rest is where each worker goes on.
	rest []chunk
}

// chunk is some rows of a block that are left.
type chunk struct {
	piece    *sorted
	block    int
	from, to int
}

// take returns the next rows for a worker. There are none if the cursor is at the end.
func (c *cursor) take(worker int) (next chunk) {
	if next = c.rest[worker]; next.from < next.to {
		c.rest[worker] = chunk{}
		return next
	}
	n := int(c.next.Add(1)) - 1
	if n >= c.end() {
		return chunk{}
	}
	i := sort.Search(len(c.pieces), func(i int) bool { return c.chunks[i+1] > n })
	p, from := c.pieces[i], (n-c.chunks[i])*c.size
	block := from / blockRows
	from %= blockRows
	return chunk{p, block, from, min(from+c.size, p.size(block))}
}

func (s *search) cursor(rows []*run) *cursor {
	var pieces []*sorted
	for _, r := range rows {
		pieces = append(pieces, r.pieces...)
	}
	return s.cursorOfPieces(pieces)
}

func (s *search) cursorOfPieces(pieces []*sorted) *cursor {
	n := 0
	for _, p := range pieces {
		n += p.n
	}
	// If there is enough work for all, each block is for one worker. Otherwise, several read it.
	c := &cursor{pieces: pieces, chunks: make([]int, 1, len(pieces)+1), size: blockRows, rest: make([]chunk, len(s.workers))}
	if n < 8*blockRows*len(s.workers) {
		c.size = 16
	}
	for i, p := range pieces {
		c.chunks = append(c.chunks, c.chunks[i]+(p.n+c.size-1)/c.size)
	}
	return c
}

func (c *cursor) end() int { return c.chunks[len(c.pieces)] }

func (c *cursor) over() bool {
	return int(c.next.Load()) >= c.end() && !slices.ContainsFunc(c.rest, func(r chunk) bool { return r.from < r.to })
}

// each calls f for each of the rows of a table, on all workers, with the state in w.state. It ends at any error, or
// when pause, which can be nil, becomes true. Then the cursor is where it has to go on.
func (s *search) each(ctx context.Context, t *table, c *cursor, pause *atomic.Bool, f func(w *worker) error) error {
	var mu sync.Mutex
	var first error
	var failed atomic.Bool
	work := func(w *worker) {
		k := t.shape.words
		for !failed.Load() {
			rows := c.take(w.number)
			if rows.from == rows.to {
				return
			}
			keys, _ := w.a.in.read(t.shape, rows.piece, rows.block)
			for ; rows.from < rows.to; rows.from++ {
				// A single row can lead to a lot, so this cannot wait until the end of the chunk.
				if s.stop.Load() || pause != nil && pause.Load() {
					c.rest[w.number] = rows
					return
				}
				t.shape.unpack(w.row, keys[rows.from*k:(rows.from+1)*k])
				s.vars.values(w.state, w.row, t.shape.columns)
				if err := f(w); err != nil {
					failed.Store(true)
					mu.Lock()
					first = err
					mu.Unlock()
					return
				}
			}
		}
	}
	var wg sync.WaitGroup
	left := c.end() - int(c.next.Load())
	for i, w := range s.workers[1:] {
		if r := c.rest[w.number]; i+1 < left || r.from < r.to {
			wg.Go(func() { work(w) })
		}
	}
	work(s.workers[0])
	wg.Wait()
	if err := s.stopped(ctx); err != nil {
		return err
	}
	return first
}

// properties evaluates the invariants and the open observations in each state of a level.
func (s *search) properties(ctx context.Context, level []*run, r *Result) error {
	type property struct {
		condition int
		want      bool
		traces    map[int]*Trace
		// If nobody shows the trace, it would take long and much memory to find it. Then seen is all that counts, and add is nil.
		seen  atomic.Bool
		add   func(w *worker)
		found func() *table
	}
	var ps []*property
	for _, c := range s.o.Invariants {
		p := &property{condition: c, want: false, traces: r.Violated}
		p.add, p.found = collector(s.states)
		ps = append(ps, p)
	}
	for _, c := range s.o.Observations {
		if r.Reached[c] == nil {
			p := &property{condition: c, want: true, traces: r.Reached}
			if s.o.StopWhenReached || s.o.traceReached {
				p.add, p.found = collector(s.states)
			}
			ps = append(ps, p)
		}
	}
	if len(ps) == 0 {
		return nil
	}
	addMistake, mistakes := collector(s.states)
	if err := s.each(ctx, s.states, s.cursor(level), nil, func(w *worker) error {
		failed := false
		for _, p := range ps {
			got, err := w.Holds(p.condition, w.state)
			failed = failed || err != nil
			switch {
			case err != nil || got != p.want:
			case p.add != nil:
				p.add(w)
			case !p.seen.Load():
				p.seen.Store(true)
			}
		}
		if failed {
			addMistake(w)
		}
		return nil
	}); err != nil {
		return err
	}
	for _, p := range ps {
		if p.add == nil {
			if p.seen.Load() {
				p.traces[p.condition] = &Trace{}
			}
		} else if t := p.found(); t != nil {
			p.traces[p.condition] = s.trace(t, r.Depth, nil)
		}
	}
	t := mistakes()
	if t == nil {
		return nil
	}
	e := &SpecError{}
	e.Trace = s.trace(t, r.Depth, func(state exec.State) {
		for _, p := range ps {
			if _, err := s.workers[0].Holds(p.condition, state); err != nil {
				e.Property = p.condition
				e.Err = s.explain(err, func(x *exec.Explainer) error { return x.Property(p.condition, state) })
				return
			}
		}
	})
	if len(r.Violated) == 0 {
		return e
	}
	r.Mistake = e
	return nil
}
