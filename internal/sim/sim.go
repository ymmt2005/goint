// Package sim runs tests and simulations. They take one random way through a spec at a time, where package check goes all of them.
package sim

import (
	"context"
	"errors"
	"math"
	"runtime"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// Options says how to run tests.
type Options struct {
	// Seed is the seed of the first sample. Each other sample has the seed after that of the one before.
	Seed uint64
	// Samples is how often a test runs, if it makes random choices.
	Samples int
	// Traces explains the first sample of a test that passes, too.
	Traces bool
	// Workers is how many samples run at the same time. 0 stands for the number of processors. It makes no difference to the result.
	Workers int
	// Off switches off optimizations, for tests.
	Off exec.Optimization
}

// Result is that of one test.
type Result struct {
	// Test is the number of the condition.
	Test int
	OK   bool
	// Samples counts the samples up to the first one that failed.
	Samples int

	// Trace has the states up to the failure. If the test passes, it is that of the first sample, and only there with the option Traces or if the program calls q::debug.
	Trace *check.Trace

	// The others are only there if the test failed.

	// Seed repeats the failure in one sample.
	Seed uint64
	// Err is the mistake, with an *exec.Mistake inside. It is nil if the test is false.
	Err error
}

// Test runs the conditions of a program as tests, and calls report for each of them. It returns an error only if the spec cannot run, or if the context ends.
func Test(ctx context.Context, p *core.Program, o Options, report func(*Result)) error {
	m, err := exec.New(p, exec.Options{Runs: true, Tests: true, Off: o.Off})
	if err != nil {
		return err
	}
	if err := check.Assumptions(ctx, p); err != nil {
		return err
	}
	if o.Workers <= 0 {
		o.Workers = runtime.GOMAXPROCS(0)
	}
	var shared counters
	defer context.AfterFunc(ctx, func() { shared.stop.Store(true) })()
	runners := make([]*exec.Runner, o.Workers)
	for i := range runners {
		runners[i] = m.Runner(&shared.stop)
	}
	for i := range p.Conditions {
		r := &Result{Test: i, OK: true, Samples: 1}
		ok, random, _, err := runners[0].Run(i, o.Seed)
		switch {
		case err != nil || !ok:
			r.OK = false
		case random && o.Samples > 1:
			r.Samples = o.Samples
			// Sample 0 has run already.
			failed := shared.search(len(runners), 1, int64(o.Samples), func(worker int, sample int64) bool {
				ok, _, _, err := runners[worker].Run(i, o.Seed+uint64(sample))
				return !ok || err != nil
			})
			if failed < int64(o.Samples) {
				r.OK, r.Samples = false, int(failed)+1
			}
		}
		if ctx.Err() != nil {
			return ctx.Err()
		}
		seed := o.Seed
		if !r.OK {
			seed += uint64(r.Samples - 1)
			r.Seed = seed
		}
		if !r.OK || o.Traces || m.Debugs {
			if err := explain(ctx, p, r, seed); err != nil {
				return err
			}
		}
		report(r)
	}
	return nil
}

// search gives the samples from a number on to workers that run side by side, and returns the number of the first one that ends the search, or math.MaxInt64. run reports whether a sample
// does. The number does not depend on the workers: those before it still have to run, since one of them can end the search, too.
func (s *counters) search(workers int, from, samples int64, run func(worker int, sample int64) (ends bool)) int64 {
	var last atomic.Int64
	last.Store(math.MaxInt64)
	s.next.Store(from)
	var wg sync.WaitGroup
	for w := range workers {
		wg.Go(func() {
			for i := s.next.Add(1) - 1; i < min(last.Load(), samples); i = s.next.Add(1) - 1 {
				if !run(w, i) {
					continue
				}
				for l := last.Load(); i < l && !last.CompareAndSwap(l, i); l = last.Load() {
				}
				return
			}
		})
	}
	wg.Wait()
	return last.Load()
}

// errOther means that the way that a sample takes depends on more than its seed. It must not pass for a good result.
var errOther = errors.New("a sample gave another result when it ran again to explain it. This is a bug of goint")

// explain runs a sample again, to say what happened.
func explain(ctx context.Context, p *core.Program, r *Result, seed uint64) error {
	m, err := exec.New(p, exec.Options{Runs: true, Tests: true, Explain: true})
	if err != nil {
		return err
	}
	var stop atomic.Bool
	defer context.AfterFunc(ctx, func() { stop.Store(true) })()
	ok, _, t, err := m.Runner(&stop).Run(r.Test, seed)
	if ctx.Err() != nil {
		return ctx.Err()
	}
	if (ok && err == nil) != r.OK {
		return errOther
	}
	r.Err, r.Trace = err, traceOf(m, t)
	return nil
}

func traceOf(m *exec.Model, t *exec.RunTrace) *check.Trace {
	out := &check.Trace{Vars: m.Vars, Steps: t.Steps, Messages: t.Messages}
	for _, s := range t.States {
		out.States = append(out.States, []value.Value(s))
	}
	return out
}
