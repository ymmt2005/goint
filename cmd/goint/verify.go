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
	"github.com/ymmt2005/goint/internal/syntax"
)

const verifyUsage = `goint verify FILE [flags]

Checks the invariants of a module in every state that it can reach. Without --invariant, these are
the definitions of the module that start with "invariant", with those that it imports without a
prefix. A module in between has to export them. goint also says which of its observations no state reaches.
With --temporal, it also checks temporal properties, such as "every request gets an answer at some time".

The flags have the meaning that they have for quint verify --backend=tlc, but for --max-steps,
which TLC ignores.

Exit codes:
  0  every invariant holds in every state, and every --temporal property for every behavior. Or an --observation is
     reached. The search ends there, so an invariant may still be false in a later state, and goint does not check the
     temporal properties
  1  an invariant or a --temporal property is false, or no state reaches an --observation
  2  there is no answer, since the arguments or the spec have a mistake, since a temporal property is too large, or
     since there is nothing to check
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
	// shared is SharedHeap of check.Options.
	shared bool
	result
}

// result is what goint check wants to know besides the exit code.
type result struct {
	states int
	// unreached are the observations that no state reaches.
	unreached []string
	// forever is true if a temporal property is false, and not an invariant.
	forever bool
	// unfair are the temporal properties that assume a fairness that is not always possible.
	unfair []string
	// unclear has a warning for each one for which goint could not find this out.
	unclear []string
	// stuck is true if no step is possible.
	stuck bool
	// full is true if the limit on the memory kept goint from an answer, also from one about the fairness.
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
	fs.Func("temporal", "temporal properties that must hold, as `expressions` separated by commas. goint checks no others, since many definitions "+
		"with this name are only assumptions", func(s string) error {
		ps, err := syntax.SplitExprs("the list", s)
		if err == nil && len(ps) == 0 {
			err = errors.New("there is no property in it")
		}
		v.temporal = append(v.temporal, ps...)
		return err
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
	o := check.Options{
		Invariants: conditions(q.invariants), Observations: conditions(q.observations), Temporal: conditions(q.temporal),
		StopWhenReached: len(v.observations) > 0, MaxStates: v.maxStates, MaxSteps: v.maxSteps, MaxHeap: heap, SharedHeap: v.shared,
	}
	if !v.quiet {
		p := progress(stderr, func(n ...int) string { return fmt.Sprintf("%d states so far, up to %d steps", n[0], n[1]) })
		o.Progress = func(states, steps int) { p(states, steps) }
	}
	r, err := check.Run(ctx, q.program, o)
	took := time.Since(start).Round(100 * time.Microsecond)
	if err != nil && ctx.Err() != nil {
		return fail(errors.New("interrupted"))
	}
	f := &findings{v: v, q: q, w: stdout, names: report.NewNames(q.program)}
	if e := (*check.SpecError)(nil); errors.As(err, &e) {
		f.mistake(e)
		if err := f.write("failure", []*group{{trace: e.Trace}}); err != nil {
			return fail(err)
		}
		return exitNoAnswer
	}
	if err != nil {
		return fail(err)
	}
	f.found = r
	f.searched = fmt.Sprintf("%s, up to %s, %v", report.Count(r.States, "state"), report.Count(r.Depth, "step"), took)
	v.states, v.stuck, v.full = r.States, r.Complete && !r.Stepped, isFull(r)
	code, err := f.report()
	if err != nil {
		return fail(err)
	}
	return code
}

// isFull reports whether the memory was not enough for all that goint wanted to find out.
func isFull(r *check.Result) bool {
	full := r.Limit == check.HeapLimit
	for _, a := range r.Temporal {
		full = full || a.Limit == check.HeapLimit
	}
	return full
}

// findings writes what a search found.
type findings struct {
	v     *verification
	q     *question
	found *check.Result
	w     io.Writer
	names report.Names
	// searched says how far the search came.
	searched string
}

func (f *findings) printf(format string, args ...any) { fmt.Fprintf(f.w, format, args...) }

// list writes some properties in one line, if there are any.
func (f *findings) list(what string, ps []property) {
	if len(ps) > 0 {
		f.printf("%s: %s\n", what, texts(ps))
	}
}

func (f *findings) mistake(e *check.SpecError, printed ...*check.Trace) {
	report.Mistake(f.w, f.names, e, propertyOf(slices.Concat(f.q.invariants, f.q.observations, f.q.temporal)), printed...)
}

// write writes the traces for --out-itf.
func (f *findings) write(status string, gs []*group) error {
	for i, g := range gs {
		if err := f.v.out.write(f.v.file, status, f.v.out.path("", i, i > 0), g.trace); err != nil {
			return err
		}
	}
	f.v.out.say(f.w)
	return nil
}

// report writes everything, and returns the exit code.
func (f *findings) report() (code int, err error) {
	r, invs, obs := f.found, f.q.invariants, f.q.observations
	// A temporal property is false, has a mistake or holds, or the search stopped before it had an answer.
	violated, mistakes := maps.Clone(r.Violated), []*check.SpecError(nil)
	var holds, open []property
	for _, p := range f.q.temporal {
		switch a := r.Temporal[p.condition]; {
		case a == nil:
			open = append(open, p)
		case a.Mistake != nil:
			mistakes = append(mistakes, a.Mistake)
		case a.Violated != nil:
			f.v.forever = true
			violated[p.condition] = a.Violated
		default:
			holds = append(holds, p)
		}
	}
	if r.Mistake != nil {
		mistakes = append(mistakes, r.Mistake)
	}
	undecided := "No answer for these temporal properties, since the search stopped "
	if r.Limit != check.NoLimit {
		undecided += "at " + f.v.limitText(r.Limit)
	} else {
		undecided += "before"
	}

	if len(violated)+len(mistakes) > 0 {
		code = exitNoAnswer
		gs := byTrace(slices.Concat(invs, f.q.temporal), violated)
		for _, g := range gs {
			report.Trace(f.w, f.names, g.trace)
			when := "false after " + report.Count(len(g.trace.States)-1, "step")
			if g.trace.Loop != nil {
				when = "false for this behavior"
			}
			f.printf("[violation] %s: %s\n\n", texts(g.properties), when)
		}
		printed := slices.Collect(maps.Values(violated))
		for _, e := range mistakes {
			f.mistake(e, printed...)
			printed = append(printed, e.Trace)
		}
		what, status := "No answer", "failure"
		if len(violated) > 0 {
			code, what, status = exitNo, "Found a violation", "violation"
		} else {
			for _, e := range mistakes {
				if len(e.Trace.States) > 0 {
					gs = append(gs, &group{trace: e.Trace})
				}
			}
		}
		f.printf("%s (%s)\n", what, f.searched)
		if r.Complete {
			holds = slices.Concat(slices.DeleteFunc(slices.Clone(invs), func(p property) bool { return violated[p.condition] != nil }), holds)
		}
		f.list("These hold", holds)
		f.list(undecided, open)
		if r.Complete {
			f.warnings(true)
		}
		return code, f.write(status, gs)
	}
	if len(f.v.observations) > 0 && len(r.Reached) > 0 {
		gs := byTrace(obs, r.Reached)
		for _, g := range gs {
			report.Trace(f.w, f.names, g.trace)
			f.printf("[observed] %s: true after %s\n\n", texts(g.properties), report.Count(len(g.trace.States)-1, "step"))
		}
		f.printf("Stopped there (%s)\n", f.searched)
		f.list("Checked invariants, but only up to there", invs)
		f.list(undecided, open)
		return 0, f.write("observed", gs)
	}

	switch asked := len(f.v.observations) > 0; {
	case asked && r.Complete:
		code = exitNo
		f.printf("[not observed] No reachable state satisfies %s (%s)\n", texts(obs), f.searched)
	case r.Limit != check.NoLimit:
		code = exitIncomplete
		found := ""
		if len(invs) > 0 {
			found = ". No violation so far"
		}
		f.printf("[incomplete] The search stopped at %s%s (%s)\n", f.v.limitText(r.Limit), found, f.searched)
		if r.Limit == check.HeapLimit && !r.Complete {
			f.printf("If a list or a set in the state grows without end, more memory does not help\n")
		}
	default:
		f.printf("[ok] No violation found (%s)\n", f.searched)
	}
	if r.Complete && r.Limit != check.NoLimit {
		f.list("These hold", slices.Concat(invs, holds))
	} else {
		f.list("Checked invariants", invs)
		f.list("Checked temporal properties", holds)
	}
	f.list(undecided, open)
	f.warnings(!r.Complete)
	f.v.out.say(f.w)
	return code, nil
}

// warnings writes what the user should know although it is no violation. all says whether to name those observations, too, that the user asked for.
func (f *findings) warnings(all bool) {
	r := f.found
	if len(f.v.observations) == 0 || all {
		var reached, missing []property
		for _, p := range f.q.observations {
			if r.Reached[p.condition] != nil {
				reached = append(reached, p)
			} else {
				missing = append(missing, p)
			}
		}
		f.list("Reached observations", reached)
		if r.Complete {
			for _, p := range missing {
				f.v.unreached = append(f.v.unreached, p.text)
			}
			f.list("[warning] No state reaches these observations", missing)
		} else {
			f.list("Observations not reached so far", missing)
		}
	}
	f.q.warn(f.w)
	paths := map[int]*check.Trace{}
	unclear := map[check.Limit][]property{}
	for _, p := range f.q.temporal {
		if a := r.Temporal[p.condition]; a != nil && a.Unfair != nil {
			paths[p.condition] = a.Unfair
		} else if a != nil && a.Unclear {
			unclear[a.Limit] = append(unclear[a.Limit], p)
		}
	}
	for _, g := range byTrace(f.q.temporal, paths) {
		f.v.unfair = append(f.v.unfair, texts(g.properties))
		f.printf("[warning] "+unfair+"\n\n", texts(g.properties))
		report.Trace(f.w, f.names, g.trace)
	}
	for _, l := range []check.Limit{check.NoLimit, check.HeapLimit} {
		if ps := unclear[l]; len(ps) > 0 {
			why := "this is too large"
			if l != check.NoLimit {
				why = "the search stopped at " + f.v.limitText(l)
			}
			warning := fmt.Sprintf(maybeUnfair, texts(ps), why)
			f.v.unclear = append(f.v.unclear, warning)
			f.printf("[warning] %s\n", warning)
		}
	}
	if f.v.stuck {
		f.printf("[warning] " + neverSteps + "\n")
	}
}

// unfair says that a temporal property holds, but does not say much.
const unfair = "%s assumes a fairness that is not possible any more after some state. So it says nothing about the behaviors that get there. Is an action missing in the step?"

// maybeUnfair says that goint does not know whether it is as with unfair, and why.
const maybeUnfair = "goint could not find out whether the fairness that %s assumes is always possible, since %s. If it is not, the property says less than it seems"

// neverSteps says that there is only little to check.
const neverSteps = "The step is not possible in any state, so only the initial states were checked"

// writeWarnings writes for goint check what an answer that is right does not say.
func (r *result) writeWarnings(w io.Writer) {
	for _, p := range r.unfair {
		fmt.Fprintf(w, "    [warning] "+unfair+"\n", p)
	}
	for _, p := range r.unclear {
		fmt.Fprintf(w, "    [warning] %s\n", p)
	}
	if r.stuck {
		fmt.Fprintln(w, "    [warning] "+neverSteps)
	}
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
