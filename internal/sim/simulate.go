package sim

import (
	"cmp"
	"context"
	"math"
	"runtime"
	"slices"
	"sync/atomic"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// Simulation says what to simulate. The numbers are those of conditions, as in check.Options.
type Simulation struct {
	Invariants, Observations []int
	// StopWhenReached ends the simulation at the first state in which an observation is true.
	StopWhenReached bool
	// MaxSteps is the number of steps in a sample. A sample is shorter if a step is not possible.
	MaxSteps int
	// Longest is how many traces to return if no sample ends the simulation.
	Longest int
	Options
	// Progress is called from time to time, if it is not nil.
	Progress func(samples int)
}

// Outcome is the result of a simulation. The simulation ends at the first sample, by its number, that breaks an invariant, has a
// mistake, or reaches an observation if that is to stop it.
type Outcome struct {
	// Samples counts the samples up to the one that ended the simulation.
	Samples int

	// Violated and Reached have the invariants that are false and the observations that are true in the last state of the trace.
	Violated, Reached []int
	// Trace is that of the sample that ended the simulation. It is nil if none did.
	Trace *check.Trace
	// Seed repeats this sample.
	Seed uint64

	// The others are only there if no sample ended the simulation.

	// Observed counts the samples that reached each observation.
	Observed []int
	// Impossible counts the samples in which the initial action was not possible.
	Impossible int
	// Unset are the variables that have no value in some state, since an action did not set them.
	Unset []string
	// Shortest and Longest are the numbers of steps in a sample, and Steps is their sum.
	Shortest, Longest, Steps int
	// Traces are those of the longest samples, and the first ones of the same length. Simulation.Longest says how many.
	Traces []*check.Trace
	// First is the trace of the first sample if the program calls q::debug.
	First *check.Trace

	// long has the longest samples in this order.
	long []length
}

// length is the number of steps of a sample.
type length struct {
	sample int64
	steps  int
}

// Simulate runs samples of a spec. If the spec has a mistake in a state, the error is a *check.SpecError. The outcome is there, too, and
// has the seed.
func Simulate(ctx context.Context, p *core.Program, o Simulation) (*Outcome, error) {
	m, err := exec.New(p, exec.Options{Runs: true, Off: o.Off})
	if err != nil {
		return nil, err
	}
	if err := check.Assumptions(ctx, p); err != nil {
		return nil, err
	}
	if o.Workers <= 0 {
		o.Workers = runtime.GOMAXPROCS(0)
	}
	var shared counters
	defer context.AfterFunc(ctx, func() { shared.stop.Store(true) })()
	outs := make([]*Outcome, min(o.Workers, o.Samples))
	samplers := make([]*sampler, len(outs))
	for i := range outs {
		outs[i] = &Outcome{Observed: make([]int, len(o.Observations)), Shortest: math.MaxInt}
		samplers[i] = &sampler{o: &o, r: m.Runner(&shared.stop), seen: make([]bool, len(o.Observations)), unset: make([]bool, len(m.Vars)), known: new(known)}
	}
	var last int64
	done := make(chan struct{})
	go func() {
		defer close(done)
		last = shared.search(len(outs), 0, int64(o.Samples), func(worker int, sample int64) bool {
			s := samplers[worker]
			if s.run(o.Seed + uint64(sample)) {
				return true
			}
			outs[worker].add(s, sample)
			return false
		})
	}()
	o.watch(done, func() int { return int(min(shared.next.Load(), int64(o.Samples))) })
	if err := ctx.Err(); err != nil {
		return nil, err
	}

	if last < math.MaxInt64 {
		return o.explain(ctx, p, int(last))
	}
	all := &Outcome{Samples: o.Samples, Observed: make([]int, len(o.Observations)), Shortest: math.MaxInt}
	for _, out := range outs {
		all.Impossible += out.Impossible
		all.Steps += out.Steps
		all.Shortest, all.Longest = min(all.Shortest, out.Shortest), max(all.Longest, out.Longest)
		for i, n := range out.Observed {
			all.Observed[i] += n
		}
	}
	for i, v := range m.Vars {
		if slices.ContainsFunc(samplers, func(s *sampler) bool { return s.unset[i] }) {
			all.Unset = append(all.Unset, v)
		}
	}
	if all.Impossible == all.Samples {
		all.Shortest = 0
	}
	if !m.Debugs && o.Longest == 0 {
		return all, nil
	}
	again, err := o.explainer(ctx, p)
	if err != nil {
		return nil, err
	}
	// This is the first use of the model, since it keeps the values of some definitions, and then their messages do not come again.
	if m.Debugs {
		if _, all.First, err = again(0, false); err != nil {
			return nil, err
		}
	}
	for _, out := range outs {
		for _, l := range out.long {
			all.keep(l, o.Longest)
		}
	}
	for _, l := range all.long {
		_, t, err := again(l.sample, false)
		if err != nil {
			return nil, err
		}
		all.Traces = append(all.Traces, t)
	}
	return all, nil
}

// counters are what the workers share. They read stop all the time, so nothing else that changes may be in the same line of the cache.
type counters struct {
	_    [64]byte
	stop atomic.Bool
	_    [64]byte
	next atomic.Int64
	_    [64]byte
}

// watch calls Progress until the simulation is done.
func (o *Simulation) watch(done chan struct{}, samples func() int) {
	if o.Progress == nil {
		<-done
		return
	}
	t := time.NewTicker(time.Second)
	defer t.Stop()
	for {
		select {
		case <-done:
			return
		case <-t.C:
			o.Progress(samples())
		}
	}
}

// add counts a sample that did not end the simulation.
func (o *Outcome) add(s *sampler, sample int64) {
	if s.steps < 0 {
		o.Impossible++
		return
	}
	o.keep(length{sample, s.steps}, s.o.Longest)
	o.Steps += s.steps
	o.Shortest, o.Longest = min(o.Shortest, s.steps), max(o.Longest, s.steps)
	for i, seen := range s.seen {
		if seen {
			o.Observed[i]++
		}
	}
}

// keep adds a sample to the n longest ones if it is one of them.
func (o *Outcome) keep(l length, n int) {
	at, _ := slices.BinarySearchFunc(o.long, l, func(a, b length) int { return cmp.Or(cmp.Compare(b.steps, a.steps), cmp.Compare(a.sample, b.sample)) })
	if at < n {
		o.long = slices.Insert(o.long, at, l)
		o.long = o.long[:min(n, len(o.long))]
	}
}

// sampler runs one sample after another.
type sampler struct {
	o *Simulation
	r *exec.Runner

	// The others are about the last sample.

	// steps is the number of steps. It is -1 if the initial action was not possible.
	steps int
	// seen says which observations were true in a state.
	seen []bool
	// err is a mistake, and property is the condition that it is in, or 0 if it is in an action.
	err      error
	property int

	// known is nil for a sample that must evaluate everything, since somebody sees the messages.
	known *known
	// violated are the invariants that are false in the last state.
	violated []int
	// unset says which variables had no value in a state of any sample.
	unset []bool
}

// known remembers states in which the invariants are true. Samples come to the same states again and again.
type known struct {
	hashes []uint64
	states []value.Value
	stored []bool
	// observed has the observations that are true in each state, one after another.
	observed []bool
}

// knownStates is how many states known has room for. It is a power of 2.
const knownStates = 1 << 12

// find returns the place for a state, and whether it is there. The place is -1 if the state has a set whose elements are not listed.
func (k *known) find(s exec.State, observations int) (at int, ok bool) {
	h := uint64(len(s))
	for _, v := range s {
		if v == nil {
			h = value.Mix(h, 0)
			continue
		}
		if set, isSet := v.(value.Set); isSet {
			if _, listed := set.(*value.FiniteSet); !listed {
				return -1, false
			}
		}
		h = value.Mix(h, v.Hash())
	}
	if k.hashes == nil {
		k.hashes = make([]uint64, knownStates)
		k.states = make([]value.Value, knownStates*len(s))
		k.stored = make([]bool, knownStates)
		k.observed = make([]bool, knownStates*observations)
	}
	at = int(h % knownStates)
	old := k.states[at*len(s) : (at+1)*len(s)]
	if k.stored[at] && k.hashes[at] == h && slices.EqualFunc(old, s, func(a, b value.Value) bool {
		return a == nil && b == nil || a != nil && b != nil && value.Equal(a, b)
	}) {
		return at, true
	}
	// The caller sets stored again if it has all the results.
	k.hashes[at], k.stored[at] = h, false
	copy(old, s)
	return at, false
}

// run runs a sample. ends is true if it ends the simulation.
func (s *sampler) run(seed uint64) (ends bool) {
	clear(s.seen)
	s.err, s.property, s.violated = nil, 0, nil
	s.r.Begin(seed)
	action := check.Init
	for s.steps = -1; s.steps < s.o.MaxSteps; s.steps++ {
		ok, err := s.r.Do(action)
		if err != nil {
			s.err = err
			return true
		}
		// The other ways could still go on. Quint also leaves it at that.
		if !ok {
			return false
		}
		if s.look() {
			return true
		}
		action = check.Step
	}
	return false
}

// look checks the invariants and the observations in the state of the sample. A violation counts more than a mistake.
func (s *sampler) look() (ends bool) {
	state, n := s.r.State(), len(s.seen)
	at, ok := -1, false
	if s.known != nil {
		at, ok = s.known.find(state, n)
	}
	if ok {
		for i, o := range s.known.observed[at*n : (at+1)*n] {
			s.seen[i] = s.seen[i] || o
		}
		// A state with an observation that stops the simulation was the last one of this worker.
		return false
	}
	for i, v := range state {
		if v == nil {
			s.unset[i] = true
		}
	}
	for _, p := range s.o.Invariants {
		ok, err := s.r.Holds(p)
		if err != nil {
			if s.err == nil {
				s.err, s.property = err, p
			}
		} else if !ok {
			s.violated = append(s.violated, p)
		}
	}
	if len(s.violated) > 0 {
		s.err, s.property = nil, 0
		return true
	}
	if s.err != nil {
		return true
	}
	for i, p := range s.o.Observations {
		ok, err := s.r.Holds(p)
		if err != nil && s.seen[i] {
			// Quint does not look for an observation again after the sample reached it.
			at = -1
			continue
		}
		if err != nil {
			s.err, s.property = err, p
			return true
		}
		if at >= 0 {
			s.known.observed[at*n+i] = ok
		}
		s.seen[i] = s.seen[i] || ok
		ends = ends || ok && s.o.StopWhenReached
	}
	if at >= 0 {
		s.known.stored[at] = true
	}
	return ends
}

// explain runs the sample that ended the simulation again, to say what happened.
func (o *Simulation) explain(ctx context.Context, p *core.Program, sample int) (*Outcome, error) {
	out := &Outcome{Samples: sample + 1, Seed: o.Seed + uint64(sample)}
	again, err := o.explainer(ctx, p)
	if err != nil {
		return nil, err
	}
	s, trace, err := again(int64(sample), true)
	if err != nil {
		return nil, err
	}
	out.Trace = trace
	if s.err != nil {
		return out, &check.SpecError{Property: s.property, Trace: out.Trace, Err: s.err}
	}
	out.Violated = s.violated
	if len(out.Violated) == 0 {
		for i, p := range o.Observations {
			if s.seen[i] {
				out.Reached = append(out.Reached, p)
			}
		}
	}
	return out, nil
}

// explainer returns a function that runs a sample again, to say what happened. ends is what the sample did before.
func (o *Simulation) explainer(ctx context.Context, p *core.Program) (func(sample int64, ends bool) (*sampler, *check.Trace, error), error) {
	m, err := exec.New(p, exec.Options{Runs: true, Explain: true})
	if err != nil {
		return nil, err
	}
	return func(sample int64, ends bool) (*sampler, *check.Trace, error) {
		var stop atomic.Bool
		defer context.AfterFunc(ctx, func() { stop.Store(true) })()
		s := &sampler{o: o, r: m.Runner(&stop), seen: make([]bool, len(o.Observations)), unset: make([]bool, len(m.Vars))}
		ended := s.run(o.Seed + uint64(sample))
		if err := ctx.Err(); err != nil {
			return nil, nil, err
		}
		if ended != ends {
			return nil, nil, errOther
		}
		return s, traceOf(m, s.r.Trace()), nil
	}, nil
}
