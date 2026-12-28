package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"runtime/debug"
	"slices"
	"strconv"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/report"
)

const verifyUsage = `goint verify FILE [flags]

Checks the invariants of a module in every state that it can reach. Without --invariant, these are
the definitions of the module that start with "invariant", with those that it imports without a
prefix. A module in between has to export them. goint also says which of its observations no state reaches.

The flags have the meaning that they have for quint verify --backend=tlc, but for --max-steps,
which TLC ignores.

Exit codes:
  0  every invariant holds in every state, or an --observation is reached. The search ends there,
     so the invariants may still be false in a later state
  1  an invariant is false, or no state reaches an --observation
  2  there is no answer, since the arguments or the spec have a mistake, or since there is nothing to check
  3  the search stopped at a limit, and found nothing before

The exit code and the word in brackets, such as [ok], stay the same in later versions. The rest of the output
can change.

Flags:
`

// verification has the flags of goint verify.
type verification struct {
	out traceFiles
	target
	maxStates, maxSteps int
	// maxMemory is in bytes. 0 stands for no limit.
	maxMemory float64

	// quiet leaves out the progress. goint check sets it.
	quiet bool
	result
}

// result is what goint check wants to know besides the exit code.
type result struct {
	states int
	// unreached are the observations that no state reaches.
	unreached []string
	// stuck is true if no step is possible.
	stuck bool
	// full is true if the search stopped at the limit on the memory.
	full bool
}

func verify(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	v, err := parseVerify(args, stdout)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		fmt.Fprintf(stderr, "goint verify: %v\n", err)
		return exitNoAnswer
	}
	heap, end := limitMemory(v.maxMemory)
	defer end()
	return v.run(ctx, heap, stdout, stderr)
}

func parseVerify(args []string, help io.Writer) (*verification, error) {
	v := &verification{}
	fs := flag.NewFlagSet("goint verify", flag.ContinueOnError)
	v.flags(fs, "stop at the first state in which this `expression` is true, and fail if there is none")
	fs.Bool("search-observations", true, "goint always does this. The flag is there for Quint's sake")
	fs.Func("backend", "goint has only one, which takes the place of `tlc`", func(s string) error {
		if s != "tlc" {
			return errors.New("goint has nothing in place of this one")
		}
		return nil
	})
	fs.Func("temporal", "not supported yet", func(string) error {
		return errors.New("goint cannot check temporal properties yet")
	})
	v.out.flag(fs, "write the trace of a violation or an --observation to this `file`, in the Informal Trace Format. Several traces have the numbers 0, 1 and so on, for which {seq} in the name stands. Without it, the first one gets this name, and the others have their number in it")
	limits(fs, v)
	fs.Func("max-steps", "look only at states after at most so many `steps` (default: no limit)", func(s string) (err error) {
		if v.maxSteps, err = strconv.Atoi(s); err == nil && v.maxSteps < 1 {
			err = errors.New("must be at least 1")
		}
		return err
	})

	files, err := parseFlags(fs, spread(args), verifyUsage, help)
	if err != nil {
		return nil, err
	}
	if err := v.set(files); err != nil {
		return nil, err
	}
	return v, nil
}

// limits adds the flags that every search has.
func limits(fs *flag.FlagSet, v *verification) {
	fs.Func("max-states", "stop after so many `states`. 0 stands for no limit (default 100000000)", func(s string) error {
		n, err := strconv.ParseInt(s, 0, strconv.IntSize)
		if v.maxStates = int(n); err == nil && n < 0 {
			err = errors.New("cannot be negative")
		}
		return err
	})
	v.maxStates = 100_000_000
	// The limit of now is that of GOMEMLIMIT.
	v.maxMemory = min(defaultMemory, float64(debug.SetMemoryLimit(-1)))
	fs.Func("max-memory", "stop when goint uses about so many `gigabytes`. 0 stands for no limit. A single expression that "+
		"builds a huge set can need more (default 4, or GOMEMLIMIT if that is less)", func(s string) error {
		n, err := strconv.ParseFloat(s, 64)
		if err != nil || !(n >= 0 && n < 1e6) {
			return errors.New("want a number of gigabytes, such as 4 or 0.5")
		}
		v.maxMemory = n * gigabyte
		return nil
	})
}

// parseFlags reads the flags, which can stand before and after the other arguments. It returns these. After --, there are no more flags.
func parseFlags(fs *flag.FlagSet, args []string, usage string, help io.Writer) ([]string, error) {
	fs.SetOutput(io.Discard)
	var others []string
	for {
		if err := fs.Parse(args); err != nil {
			if errors.Is(err, flag.ErrHelp) {
				fmt.Fprint(help, usage)
				fs.SetOutput(help)
				fs.PrintDefaults()
			}
			return nil, err
		}
		if fs.NArg() == 0 {
			return others, nil
		}
		if read := len(args) - fs.NArg(); read > 0 && args[read-1] == "--" {
			return append(others, fs.Args()...), nil
		}
		others = append(others, fs.Arg(0))
		args = fs.Args()[1:]
	}
}

// noFile returns the error of reading a file. If the file is not there, the text is the same on all systems.
func noFile(path string, err error) error {
	if errors.Is(err, fs.ErrNotExist) {
		return fmt.Errorf("there is no file %s", path)
	}
	return err
}

// run checks the module. heap is for check.Options.
func (v *verification) run(ctx context.Context, heap uint64, stdout, stderr io.Writer) int {
	start := time.Now()
	fail := func(err error) int {
		fmt.Fprintln(stderr, err)
		return exitNoAnswer
	}
	q, err := v.load()
	if err != nil {
		return fail(err)
	}
	invs, obs := q.invariants, q.observations
	o := check.Options{
		Invariants: conditions(invs), Observations: conditions(obs),
		StopWhenReached: len(v.observations) > 0, MaxStates: v.maxStates, MaxSteps: v.maxSteps, MaxHeap: heap,
	}
	if !v.quiet {
		p := progress(stderr, func(n ...int) string { return fmt.Sprintf("%d states so far, up to %d steps", n[0], n[1]) })
		o.Progress = func(states, steps int) { p(states, steps) }
	}
	r, err := check.Run(ctx, q.program, o)
	took := time.Since(start).Round(100 * time.Microsecond)
	short := report.NewNames(q.program)
	write := func(status string, gs []*group) error {
		for i, g := range gs {
			if err := v.out.write(v.file, status, v.out.path("", i, i > 0), g.trace); err != nil {
				return err
			}
		}
		v.out.say(stdout)
		return nil
	}
	if e := (*check.SpecError)(nil); errors.As(err, &e) {
		report.Mistake(stdout, short, e, propertyOf(slices.Concat(invs, obs)))
		if err := write("failure", []*group{{trace: e.Trace}}); err != nil {
			return fail(err)
		}
		return exitNoAnswer
	}
	if err != nil && ctx.Err() != nil {
		return fail(errors.New("interrupted"))
	}
	if err != nil {
		return fail(err)
	}

	v.states, v.stuck, v.full = r.States, r.Complete && !r.Stepped, r.Limit == check.HeapLimit
	searched := fmt.Sprintf("%s, up to %s, %v", report.Count(r.States, "state"), report.Count(r.Depth, "step"), took)
	if len(r.Violated) > 0 {
		gs := byTrace(invs, r.Violated)
		for _, g := range gs {
			report.Trace(stdout, short, g.trace)
			fmt.Fprintf(stdout, "[violation] %s: false after %s\n\n", texts(g.properties), report.Count(len(g.trace.States)-1, "step"))
		}
		if r.Mistake != nil {
			report.Mistake(stdout, short, r.Mistake, propertyOf(slices.Concat(invs, obs)), slices.Collect(maps.Values(r.Violated))...)
		}
		fmt.Fprintf(stdout, "Found a violation (%s)\n", searched)
		if err := write("violation", gs); err != nil {
			return fail(err)
		}
		return exitNo
	}
	if len(v.observations) > 0 && len(r.Reached) > 0 {
		gs := byTrace(obs, r.Reached)
		for _, g := range gs {
			report.Trace(stdout, short, g.trace)
			fmt.Fprintf(stdout, "[observed] %s: true after %s\n\n", texts(g.properties), report.Count(len(g.trace.States)-1, "step"))
		}
		fmt.Fprintf(stdout, "Stopped there (%s)\n", searched)
		if len(invs) > 0 {
			fmt.Fprintf(stdout, "Checked invariants, but only up to there: %s\n", texts(invs))
		}
		if err := write("observed", gs); err != nil {
			return fail(err)
		}
		return 0
	}

	code := 0
	switch {
	case !r.Complete:
		code = exitIncomplete
		found := ""
		if len(invs) > 0 {
			found = ". No violation so far"
		}
		fmt.Fprintf(stdout, "[incomplete] The search stopped at %s%s (%s)\n", v.limitText(r.Limit), found, searched)
		if r.Limit == check.HeapLimit {
			fmt.Fprintln(stdout, "If a list or a set in the state grows without end, more memory does not help")
		}
	case len(v.observations) > 0:
		code = exitNo
		fmt.Fprintf(stdout, "[not observed] No reachable state satisfies %s (%s)\n", texts(obs), searched)
	default:
		fmt.Fprintf(stdout, "[ok] No violation found (%s)\n", searched)
	}
	if len(invs) > 0 {
		fmt.Fprintf(stdout, "Checked invariants: %s\n", texts(invs))
	}
	if len(v.observations) == 0 || !r.Complete {
		var reached, missing []property
		for _, p := range obs {
			if r.Reached[p.condition] != nil {
				reached = append(reached, p)
			} else {
				missing = append(missing, p)
			}
		}
		if len(reached) > 0 {
			fmt.Fprintf(stdout, "Reached observations: %s\n", texts(reached))
		}
		if len(missing) > 0 && !r.Complete {
			fmt.Fprintf(stdout, "Observations not reached so far: %s\n", texts(missing))
		} else if len(missing) > 0 {
			for _, p := range missing {
				v.unreached = append(v.unreached, p.text)
			}
			fmt.Fprintf(stdout, "[warning] No state reaches these observations: %s\n", texts(missing))
		}
	}
	q.warn(stdout)
	if v.stuck {
		fmt.Fprintln(stdout, "[warning] The step is not possible in any state, so only the initial states were checked")
	}
	v.out.say(stdout)
	return code
}

// propertyOf returns the text of a condition.
func propertyOf(ps []property) func(condition int) string {
	return func(condition int) string {
		return ps[slices.IndexFunc(ps, func(p property) bool { return p.condition == condition })].text
	}
}

// group has the properties that share a trace.
type group struct {
	trace      *check.Trace
	properties []property
}

func byTrace(ps []property, traces map[int]*check.Trace) []*group {
	var out []*group
	for _, p := range ps {
		t := traces[p.condition]
		if t == nil {
			continue
		}
		i := slices.IndexFunc(out, func(g *group) bool { return report.Same(g.trace, t) })
		if i < 0 {
			i = len(out)
			out = append(out, &group{trace: t})
		}
		out[i].properties = append(out[i].properties, p)
	}
	return out
}

// progress returns a function that says from time to time how far a long search is.
func progress(w io.Writer, text func(...int) string) func(...int) {
	const every = 5 * time.Second
	last := time.Now()
	return func(n ...int) {
		if time.Since(last) >= every {
			last = time.Now()
			fmt.Fprintln(w, text(n...))
		}
	}
}

// limitText says what a search stopped at: the flag that sets the limit, with its value, if there is one.
func (v *verification) limitText(l check.Limit) string {
	switch l {
	case check.StatesLimit:
		return fmt.Sprintf("--max-states=%d", v.maxStates)
	case check.HeapLimit:
		return fmt.Sprintf("--max-memory=%.3g", v.maxMemory/gigabyte)
	case check.StepsLimit:
		return fmt.Sprintf("--max-steps=%d", v.maxSteps)
	case check.StoreLimit:
		return "the most values of a variable that goint can number"
	}
	return ""
}
