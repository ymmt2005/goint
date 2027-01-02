package goint

import (
	"context"
	"errors"
	"iter"
	"slices"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/sim"
	"github.com/ymmt2005/goint/internal/value"
)

// Limit identifies a resource or step bound reached during a check.
type Limit string

const (
	// NoLimit also applies when a violation or observation stops a search.
	NoLimit Limit = ""
	// StepsLimit means the search covered all states within MaxSteps.
	StepsLimit Limit = "steps"
	// StatesLimit is MaxStates.
	StatesLimit Limit = "states"
	// MemoryLimit is MaxHeap, or that a variable has more values than goint can number.
	MemoryLimit Limit = "memory"
)

// CheckOptions are the options of Check. The zero value has no limits.
type CheckOptions struct {
	// MaxSteps bounds the search depth. Zero means unlimited, unlike
	// [SimulateOptions.MaxSteps], where zero checks only initial states.
	MaxSteps int
	// MaxStates stops the search soon after it exceeds this count. Zero means unlimited.
	MaxStates int
	// MaxHeap limits live heap bytes across the process after garbage
	// collection. Zero means unlimited.
	MaxHeap uint64
	// StopWhenObserved ends it after the level in which a state reaches an observation.
	StopWhenObserved bool
	// Workers sets the number of search goroutines. Zero uses GOMAXPROCS.
	Workers int
	// Progress is nil, or called from time to time with the numbers so far.
	Progress func(states, steps int)
}

// CheckResult is what a search found.
type CheckResult struct {
	// States is the number of different states, and Steps how many steps the farthest of them needs.
	States, Steps int
	// Complete reports whether the search visited every reachable state.
	// If Limit is StepsLimit, the search covered all states within MaxSteps.
	// A complete search can still have Errors or Undecided properties.
	// Use [CheckResult.FullyChecked] to test for both.
	Complete bool
	// Limit is what ended the search early.
	Limit Limit
	// Stuck reports whether no step was possible in any state, although the search looked for one. Then only the initial states are checked.
	Stuck bool
	// Violations has the properties that are false, in the order of the Spec.
	Violations []Violation
	// Observed has the observations that are true in some state. With StopWhenObserved, each has a shortest trace.
	Observed []Observed
	// Undecided are the temporal properties without an answer.
	Undecided []string
	// Unfair are the temporal properties that hold, but only since they assume a fairness that is impossible after some state, to which the trace leads.
	Unfair []Violation
	// UncheckedFairness lists properties that hold but whose fairness
	// assumptions could not be checked for feasibility.
	UncheckedFairness []FairnessWarning
	// Errors are mistakes in other properties, which the search found beside a violation, or in temporal properties.
	Errors []*RunError
}

// FullyChecked reports whether the search visited all reachable states
// and finished evaluating the requested properties and fairness assumptions.
// Check Violations, Observed and Unfair separately for the outcomes.
func (r *CheckResult) FullyChecked() bool {
	return r.Complete && len(r.Errors) == 0 && len(r.Undecided) == 0 && len(r.UncheckedFairness) == 0
}

// FairnessWarning explains why a fairness check could not finish.
type FairnessWarning struct {
	Property string
	// Limit is MemoryLimit for a heap bound or NoLimit if the problem
	// exceeds the capacity of the fairness checker.
	Limit Limit
}

// Violation pairs a failed property with a counterexample. An invariant
// has a shortest trace to the violation. A temporal property has a loop.
type Violation struct {
	Property string
	Trace    *Trace
}

// Observed is an observation that a state reaches. Trace can be nil.
type Observed struct {
	Property string
	Trace    *Trace
}

// Check searches reachable states. A specification error that stops the
// search returns a *[RunError]. A successful call may still report property
// evaluation errors in [CheckResult.Errors].
func (m *Model) Check(ctx context.Context, o CheckOptions) (*CheckResult, error) {
	if o.MaxSteps < 0 || o.MaxStates < 0 || o.Workers < 0 {
		return nil, errors.New("goint: limits and worker counts cannot be negative")
	}
	r, err := check.Run(ctx, m.program, check.Options{
		Invariants: m.invariants, Observations: m.observations, Temporal: m.temporal,
		StopWhenReached: o.StopWhenObserved, Workers: o.Workers, MaxSteps: o.MaxSteps, MaxStates: o.MaxStates, MaxHeap: o.MaxHeap, Progress: o.Progress,
	})
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if err != nil {
		return nil, m.runError(err)
	}
	return m.checkResult(r), nil
}

func (m *Model) checkResult(r *check.Result) *CheckResult {
	out := &CheckResult{
		States: r.States, Steps: r.Depth, Complete: r.Complete, Limit: limitOf(r.Limit),
		// At a limit, there may be a step that the search did not come to.
		Stuck: r.Complete && !r.Stepped,
	}
	failed := func(e *check.SpecError) {
		if e != nil {
			out.Errors = append(out.Errors, m.specError(e))
		}
	}
	for _, c := range m.invariants {
		if t := r.Violated[c]; t != nil {
			out.Violations = append(out.Violations, Violation{Property: m.property(c), Trace: m.trace(t)})
		}
	}
	failed(r.Mistake)
	for _, c := range m.observations {
		if t, ok := r.Reached[c]; ok {
			found := Observed{Property: m.property(c)}
			if t != nil && len(t.States) > 0 {
				found.Trace = m.trace(t)
			}
			out.Observed = append(out.Observed, found)
		}
	}
	for _, c := range m.temporal {
		switch a := r.Temporal[c]; {
		case a == nil:
			out.Undecided = append(out.Undecided, m.property(c))
		case a.Mistake != nil:
			failed(a.Mistake)
		case a.Violated != nil:
			out.Violations = append(out.Violations, Violation{Property: m.property(c), Trace: m.trace(a.Violated)})
		case a.Unfair != nil:
			out.Unfair = append(out.Unfair, Violation{Property: m.property(c), Trace: m.trace(a.Unfair)})
		case a.Unclear:
			out.UncheckedFairness = append(out.UncheckedFairness, FairnessWarning{
				Property: m.property(c), Limit: limitOf(a.Limit),
			})
		}
	}
	return out
}

func limitOf(l check.Limit) Limit {
	switch l {
	case check.NoLimit:
		return NoLimit
	case check.StepsLimit:
		return StepsLimit
	case check.StatesLimit:
		return StatesLimit
	}
	return MemoryLimit
}

// SimulateOptions are the options of Simulate.
type SimulateOptions struct {
	// Seed determines all random choices. Runs are reproducible across
	// machines but can differ across goint versions and from Quint.
	Seed uint64
	// Samples sets the number of runs. Zero selects 10,000.
	Samples int
	// MaxSteps bounds the length of each sample. Zero checks only initial
	// states, unlike [CheckOptions.MaxSteps], where zero means unlimited.
	MaxSteps int
	// Traces retains this many of the longest runs if no sample stops the simulation.
	Traces int
	// StopWhenObserved ends the simulation at the first sample that reaches an observation.
	StopWhenObserved bool
	// Workers sets the number of sampling goroutines. Zero uses GOMAXPROCS.
	Workers int
	// Progress is nil, or called from time to time with the number of samples so far.
	Progress func(samples int)
}

// SimulateResult summarizes the samples up to the end of a simulation.
type SimulateResult struct {
	// Samples counts the samples up to the one that ended the simulation.
	Samples int
	// Violated are the invariants that are false in the last state of Trace.
	Violated []string
	// Observed lists observations reached across all samples, or just the
	// terminating sample when Trace is non-nil. Invariants are checked
	// first, so observations in a violating state are not evaluated.
	Observed []string
	// Trace is the sample that ended the simulation, or nil if none did.
	// To replay a non-nil trace, use Seed with Samples set to 1.
	Trace *Trace
	Seed  uint64

	// The others are only there if no sample ended the simulation.

	// Traces are those of the longest samples.
	Traces []*Trace
	// Impossible counts the samples in which the initial action was not possible. If it is the same as Samples, nothing was checked.
	Impossible int
	// Shortest and Longest are the numbers of steps in the other samples.
	Shortest, Longest int
	// Unset are the variables that an action did not set. Check takes that for a mistake.
	Unset []string
}

// Simulate samples random runs and may miss violations. A *[RunError]
// comes with a result whose Seed reproduces the failing sample.
func (m *Model) Simulate(ctx context.Context, o SimulateOptions) (*SimulateResult, error) {
	if o.Samples < 0 || o.MaxSteps < 0 || o.Traces < 0 || o.Workers < 0 {
		return nil, errors.New("goint: the number of samples, steps, traces or workers cannot be negative")
	}
	if o.Samples == 0 {
		o.Samples = 10_000
	}
	r, err := sim.Simulate(ctx, m.program, sim.Simulation{
		Invariants: m.invariants, Observations: m.observations, StopWhenReached: o.StopWhenObserved,
		MaxSteps: o.MaxSteps, Longest: o.Traces, Progress: o.Progress,
		Options: sim.Options{Seed: o.Seed, Samples: o.Samples, Workers: o.Workers},
	})
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if r == nil {
		return nil, m.runError(err)
	}
	out := &SimulateResult{
		Samples: r.Samples, Violated: m.texts(r.Violated), Observed: m.texts(r.Reached), Trace: m.trace(r.Trace), Seed: r.Seed,
		Impossible: r.Impossible, Shortest: r.Shortest, Longest: r.Longest, Unset: r.Unset,
	}
	for i, n := range r.Observed {
		if n > 0 {
			out.Observed = append(out.Observed, m.property(m.observations[i]))
		}
	}
	for _, t := range r.Traces {
		out.Traces = append(out.Traces, m.trace(t))
	}
	if err != nil {
		return out, m.runError(err)
	}
	return out, nil
}

// Way pairs a transition with its destination state.
type Way struct {
	Step
	// To is the state after it.
	To *State
}

// Violated returns the invariants that are false in s, in the order given in [Spec].
// An evaluation error returns a *[RunError] without a trace.
func (m *Model) Violated(s *State) ([]string, error) {
	if s == nil || s.m != m {
		return nil, errors.New("goint: the state is from another model")
	}
	var out []string
	x := m.explained.Explainer(new(atomic.Bool))
	for _, c := range m.invariants {
		ok, err := x.Holds(c, s.values)
		if err != nil {
			return nil, &RunError{Mistake: *mistake(err), Property: m.property(c), Trace: &Trace{}}
		}
		if !ok {
			out = append(out, m.property(c))
		}
	}
	return out, nil
}

// Next enumerates transitions from a state in deterministic order. Pass nil
// to enumerate initial states. Different paths may lead to the same state.
// Use [Model.Violated] to check the invariants in a resulting state.
//
// Cancellation or an evaluation error ends the sequence with a final error.
// A *[RunError] from Next has no trace.
func (m *Model) Next(ctx context.Context, from *State) iter.Seq2[Way, error] {
	return func(yield func(Way, error) bool) {
		if err := ctx.Err(); err != nil {
			yield(Way{}, err)
			return
		}
		if from != nil && from.m != m {
			yield(Way{}, errors.New("goint: the state is from another model"))
			return
		}
		if from == nil {
			if err := check.Assumptions(ctx, m.program); err != nil {
				if ctx.Err() != nil {
					err = ctx.Err()
				} else {
					err = m.runError(err)
				}
				yield(Way{}, err)
				return
			}
		}
		condition, state := check.Init, exec.State(nil)
		if from != nil {
			condition, state = check.Step, from.values
		}
		var stop atomic.Bool
		defer context.AfterFunc(ctx, func() { stop.Store(true) })()
		done := false
		err := m.explained.Explainer(&stop).Ways(condition, state, func(to exec.State, events []exec.Event) {
			if done || ctx.Err() != nil {
				return
			}
			next := &State{m: m, values: slices.Clone(to)}
			for i, v := range next.values {
				next.values[i] = value.Settle(v)
			}
			if !yield(Way{Step: stepOf(events), To: next}, nil) {
				done = true
				stop.Store(true)
			}
		})
		switch {
		case done || err == nil && ctx.Err() == nil:
		case ctx.Err() != nil:
			yield(Way{}, ctx.Err())
		default:
			yield(Way{}, &RunError{Mistake: *mistake(err), Trace: &Trace{}})
		}
	}
}
