package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/report"
	"github.com/ymmt2005/goint/internal/sim"
)

const runUsage = `goint run FILE [flags]

Goes random ways through the states of a module, and checks its invariants there. It never sees all states, so it can miss a violation.
goint verify sees them all, if there are not too many. The invariants and observations are those that goint verify checks.

The flags have the meaning that they have for quint run. The same --seed gives other choices than in Quint.

Exit codes:
  0  no violation found, or an --observation is reached
  1  an invariant is false, or no sample reaches an --observation
  2  there is no answer, since the arguments or the spec have a mistake, or since there is nothing to check

The exit code and the word in brackets, such as [ok], stay the same in later versions. The rest of the output
can change.

Flags:
`

// simulation has the flags of goint run.
type simulation struct {
	target
	maxSteps int
	random
}

// random has the flags of the commands that make random choices.
type random struct {
	seed    uint64
	samples int
}

func (r *random) flags(fs *flag.FlagSet, samples string) {
	r.seed, r.samples = rand.Uint64(), 10_000
	fs.Func("max-samples", samples+" (default 10000, or 1 with --seed)", func(s string) (err error) {
		if r.samples, err = strconv.Atoi(s); err == nil && r.samples < 1 {
			err = errors.New("must be at least 1")
		}
		return err
	})
	fs.Func("seed", "a `number` that decides all random choices, to repeat a result", func(s string) (err error) {
		r.seed, err = strconv.ParseUint(s, 0, 64)
		return err
	})
	fs.Func("backend", "goint has only one, which takes the place of `rust` and typescript", func(s string) error {
		if s != "rust" && s != "typescript" {
			return errors.New("goint has nothing in place of this one")
		}
		return nil
	})
}

// set finds the default after the flags are read.
func (r *random) set(fs *flag.FlagSet) {
	given := map[string]bool{}
	fs.Visit(func(f *flag.Flag) { given[f.Name] = true })
	if given["seed"] && !given["max-samples"] {
		r.samples = 1
	}
}

func parseRun(args []string, help io.Writer) (*simulation, error) {
	s := &simulation{maxSteps: 20}
	fs := flag.NewFlagSet("goint run", flag.ContinueOnError)
	s.target.flags(fs, "stop at the first sample in which this `expression` becomes true, and fail if there is none")
	s.random.flags(fs, "how `many` samples to take. Each is one random way")
	fs.Func("max-steps", "how many `steps` a sample has at most (default 20)", func(t string) (err error) {
		if s.maxSteps, err = strconv.Atoi(t); err == nil && s.maxSteps < 0 {
			err = errors.New("cannot be negative")
		}
		return err
	})
	files, err := parseFlags(fs, spread(args), runUsage, help)
	if err != nil {
		return nil, err
	}
	s.random.set(fs)
	return s, s.target.set(files)
}

func simulate(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	s, err := parseRun(args, stdout)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		fmt.Fprintf(stderr, "goint run: %v\n", err)
		return exitNoAnswer
	}
	return s.run(ctx, stdout, stderr)
}

func (s *simulation) run(ctx context.Context, stdout, stderr io.Writer) int {
	start := time.Now()
	fail := func(err error) int {
		if ctx.Err() != nil {
			err = errors.New("interrupted")
		}
		fmt.Fprintln(stderr, err)
		return exitNoAnswer
	}
	q, err := s.load()
	if err != nil {
		return fail(err)
	}
	invs, obs := q.invariants, q.observations
	p := progress(stderr, func(n ...int) string { return report.Count(n[0], "sample") + " so far" })
	r, err := sim.Simulate(ctx, q.program, sim.Simulation{
		Invariants: conditions(invs), Observations: conditions(obs),
		StopWhenReached: len(s.observations) > 0, MaxSteps: s.maxSteps,
		Options:  sim.Options{Seed: s.seed, Samples: s.samples},
		Progress: func(samples int) { p(samples) },
	})
	names := report.NewNames(q.program)
	repeat := func() { fmt.Fprintf(stdout, "Repeat it with --seed=%#x\n", r.Seed) }
	if e := (*check.SpecError)(nil); errors.As(err, &e) {
		report.Mistake(stdout, names, e, propertyOf(slices.Concat(invs, obs)))
		repeat()
		return exitNoAnswer
	}
	if err != nil {
		return fail(err)
	}

	ran := fmt.Sprintf("%s, %v", report.Count(r.Samples, "sample"), time.Since(start).Round(100*time.Microsecond))
	switch {
	case len(r.Violated) > 0:
		report.Trace(stdout, names, r.Trace)
		fmt.Fprintf(stdout, "[violation] %s: false after %s (%s)\n", texts(pick(invs, r.Violated)), report.Count(len(r.Trace.States)-1, "step"), ran)
		repeat()
		return exitNo
	case len(r.Reached) > 0:
		report.Trace(stdout, names, r.Trace)
		fmt.Fprintf(stdout, "[observed] %s: true after %s (%s)\n", texts(pick(obs, r.Reached)), report.Count(len(r.Trace.States)-1, "step"), ran)
		if len(invs) > 0 {
			fmt.Fprintf(stdout, "Checked invariants, but only up to there: %s\n", texts(invs))
		}
		repeat()
		return 0
	case r.Impossible == r.Samples:
		return fail(fmt.Errorf("the initial action was not possible in %s", report.Count(r.Samples, "sample")))
	}

	code := 0
	if len(s.observations) > 0 {
		code = exitNo
		fmt.Fprintf(stdout, "[not observed] No sample reached %s (%s)\n", texts(obs), ran)
	} else {
		fmt.Fprintf(stdout, "[ok] No violation found (%s)\n", ran)
	}
	if len(invs) > 0 {
		fmt.Fprintf(stdout, "Checked invariants: %s\n", texts(invs))
	}
	n := r.Samples - r.Impossible
	fmt.Fprintf(stdout, "Steps in a sample: %d to %d, and %.1f on average\n", r.Shortest, r.Longest, float64(r.Steps)/float64(n))
	if len(s.observations) == 0 {
		var missing []property
		for i, p := range obs {
			if r.Observed[i] == 0 {
				missing = append(missing, p)
				continue
			}
			fmt.Fprintf(stdout, "Observed %s in %s\n", p.text, report.Count(r.Observed[i], "sample"))
		}
		if len(missing) > 0 {
			fmt.Fprintf(stdout, "[warning] No sample reached these observations: %s\n", texts(missing))
		}
	}
	q.warn(stdout)
	if len(r.Unset) > 0 {
		var unset []string
		for _, v := range r.Unset {
			unset = append(unset, names.Of(v))
		}
		fmt.Fprintf(stdout, "[warning] An action does not set these variables. goint verify takes that for a mistake: %s\n", strings.Join(unset, ", "))
	}
	if r.Impossible > 0 {
		fmt.Fprintf(stdout, "[warning] The initial action was not possible in %s\n", report.Count(r.Impossible, "sample"))
	}
	if r.Longest == 0 && s.maxSteps > 0 {
		fmt.Fprintln(stdout, "[warning] The step was not possible in any sample, so only initial states were checked")
	}
	return code
}

// pick returns the properties with these numbers in the program.
func pick(ps []property, conditions []int) []property {
	var out []property
	for _, p := range ps {
		if slices.Contains(conditions, p.condition) {
			out = append(out, p)
		}
	}
	return out
}
