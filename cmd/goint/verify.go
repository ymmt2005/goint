package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/eval"
	"github.com/ymmt2005/goint/internal/report"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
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
	file, main, init, step string
	invariants             []string
	noInvariant            bool
	observations           []string
	maxStates, maxSteps    int
	// maxMemory is in bytes. 0 stands for no limit.
	maxMemory float64

	// read is how to read a file. The rest is for goint check.
	read func(path string) ([]byte, error)
	// noObservations leaves out those of the module.
	noObservations bool
	// quiet leaves out the progress.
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

// errNoInvariant is for an empty text, which can come from a variable of the shell that is not set. Quint checks nothing
// then.
var errNoInvariant = errors.New("there is no invariant in it. --no-invariant checks none")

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
	v := &verification{read: os.ReadFile}
	fs := flag.NewFlagSet("goint verify", flag.ContinueOnError)
	fs.StringVar(&v.main, "main", "", "the `module` to check (default: the only one, or the one with the name of the file)")
	fs.StringVar(&v.init, "init", "init", "the initial `action`")
	fs.StringVar(&v.step, "step", "step", "the `action` of a step")
	invariants := func(s string) error {
		ps, err := syntax.SplitExprs("the list", s)
		if err != nil {
			return err
		}
		if len(ps) == 0 {
			return errNoInvariant
		}
		v.invariants = append(v.invariants, ps...)
		return nil
	}
	fs.Func("invariant", "`expressions` that must be true in every state, separated by commas", invariants)
	fs.Func("invariants", "the same `expressions`, separated by spaces: --invariants a b c", invariants)
	fs.BoolVar(&v.noInvariant, "no-invariant", false, "check no invariant")
	fs.Func("observation", "stop at the first state in which this `expression` is true, and fail if there is none", func(s string) error {
		v.observations = append(v.observations, s)
		return nil
	})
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
	switch {
	case len(files) != 1:
		return nil, fmt.Errorf("want one file, got %d", len(files))
	case v.noInvariant && len(v.invariants) > 0:
		return nil, errors.New("--no-invariant cannot be combined with --invariant or --invariants")
	}
	v.file = files[0]
	return v, nil
}

// limits adds the flags that every search has.
func limits(fs *flag.FlagSet, v *verification) {
	fs.Func("max-states", "stop after so many `states`. 0 stands for no limit (default 10000000)", func(s string) error {
		n, err := strconv.ParseInt(s, 0, strconv.IntSize)
		if v.maxStates = int(n); err == nil && n < 0 {
			err = errors.New("cannot be negative")
		}
		return err
	})
	v.maxStates = 10_000_000
	// The limit of now is that of GOMEMLIMIT.
	v.maxMemory = min(defaultMemory, float64(debug.SetMemoryLimit(-1)))
	fs.Func("max-memory", "stop before goint uses more than so many `gigabytes`. 0 stands for no limit. A single expression that "+
		"builds a huge set can still need more (default 4, or GOMEMLIMIT if that is less)", func(s string) error {
		n, err := strconv.ParseFloat(s, 64)
		if err != nil || !(n >= 0 && n < 1e6) {
			return errors.New("want a number of gigabytes, such as 4 or 0.5")
		}
		v.maxMemory = n * gigabyte
		return nil
	})
}

// parseFlags reads the flags, which can stand before and after the other arguments. It returns these.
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
		others = append(others, fs.Arg(0))
		args = fs.Args()[1:]
	}
}

// spread writes --invariants a b as --invariants=a --invariants=b, since package flag knows only flags with one value. As in
// Quint, --invariants without a value changes nothing.
func spread(args []string) []string {
	var out []string
	list := false
	for i, a := range args {
		switch {
		case a == "--":
			return append(out, args[i:]...)
		case a == "--invariants" || a == "-invariants":
			list = true
		case list && !strings.HasPrefix(a, "-") && !strings.HasSuffix(a, ".qnt"):
			out = append(out, "--invariants="+a)
		default:
			list = false
			out = append(out, a)
		}
	}
	return out
}

// noFile returns the error of reading a file. If the file is not there, the text is the same on all systems.
func noFile(path string, err error) error {
	if errors.Is(err, fs.ErrNotExist) {
		return fmt.Errorf("there is no file %s", path)
	}
	return err
}

// property is an expression that is checked, as the user knows it.
type property struct {
	text string
	// name is that of its definition in the program.
	name string
}

// count returns a number with a noun.
func count(n int, noun string) string {
	if n != 1 {
		noun += "s"
	}
	return fmt.Sprintf("%d %s", n, noun)
}

func namesOf(ps []resolve.Property) []string {
	var out []string
	for _, p := range ps {
		out = append(out, p.Name)
	}
	return out
}

func texts(ps []property) string {
	var out []string
	for _, p := range ps {
		out = append(out, p.text)
	}
	return strings.Join(out, ", ")
}

// run checks the module. heap is for check.Options.
func (v *verification) run(ctx context.Context, heap uint64, stdout, stderr io.Writer) int {
	start := time.Now()
	fail := func(err error) int {
		fmt.Fprintln(stderr, err)
		return exitNoAnswer
	}
	p, err := resolve.LoadWith(v.file, v.read)
	if err != nil {
		return fail(noFile(v.file, err))
	}
	m, err := p.Main(v.main)
	if err != nil {
		return fail(err)
	}
	known, hidden := p.Properties(m, "invariant")
	invariants, unchecked := namesOf(known), namesOf(hidden)
	if v.noInvariant {
		invariants, unchecked = nil, nil
	}
	if len(v.invariants) > 0 {
		invariants, unchecked = slices.DeleteFunc(slices.Clone(v.invariants), func(s string) bool { return s == "true" }), nil
	}
	if len(invariants) == 0 && len(v.invariants) == 0 && len(v.observations) == 0 && !v.noInvariant {
		msg := fmt.Sprintf("the module %s has no invariant to check. --no-invariant accepts that", m.Name)
		if len(unchecked) > 0 {
			msg += ". An import hides these or gives them a prefix: " + strings.Join(unchecked, ", ")
		}
		return fail(errors.New(msg))
	}
	observations := v.observations
	if len(observations) == 0 && !v.noObservations {
		known, _ := p.Properties(m, "observation")
		observations = namesOf(known)
	}
	spec, names, err := compile.Module(p, m, []string{v.init, v.step}, slices.Concat(invariants, observations))
	if err != nil {
		return fail(err)
	}
	var invs, obs []property
	for i, text := range slices.Concat(invariants, observations) {
		p := property{text, names[2+i]}
		if i < len(invariants) {
			invs = append(invs, p)
		} else {
			obs = append(obs, p)
		}
	}

	o := check.Options{
		Init: names[0], Step: names[1], Invariants: names[2 : 2+len(invs)], Observations: names[2+len(invs):],
		StopWhenReached: len(v.observations) > 0, MaxStates: v.maxStates, MaxSteps: v.maxSteps, MaxHeap: heap,
	}
	if !v.quiet {
		o.Progress = progress(stderr)
	}
	r, err := check.Run(ctx, spec, o)
	took := time.Since(start).Round(100 * time.Microsecond)
	short := report.NewNames(spec)
	if mistake := (*check.SpecError)(nil); errors.As(err, &mistake) {
		v.mistake(stdout, short, mistake, slices.Concat(invs, obs))
		return exitNoAnswer
	}
	if err != nil && ctx.Err() != nil {
		return fail(errors.New("interrupted"))
	}
	if err != nil {
		return fail(err)
	}

	v.states, v.stuck, v.full = r.States, r.Complete && !r.Stepped, r.Limit == check.HeapLimit
	searched := fmt.Sprintf("%s, up to %s, %v", count(r.States, "state"), count(r.Depth, "step"), took)
	if len(r.Violated) > 0 {
		for _, g := range byTrace(invs, r.Violated) {
			report.Trace(stdout, short, g.trace)
			fmt.Fprintf(stdout, "[violation] %s: false after %s\n\n", texts(g.properties), count(len(g.trace.States)-1, "step"))
		}
		if r.Mistake != nil {
			v.mistake(stdout, short, r.Mistake, slices.Concat(invs, obs), slices.Collect(maps.Values(r.Violated))...)
		}
		fmt.Fprintf(stdout, "Found a violation (%s)\n", searched)
		return exitNo
	}
	if len(v.observations) > 0 && len(r.Reached) > 0 {
		for _, g := range byTrace(obs, r.Reached) {
			report.Trace(stdout, short, g.trace)
			fmt.Fprintf(stdout, "[observed] %s: true after %s\n\n", texts(g.properties), count(len(g.trace.States)-1, "step"))
		}
		fmt.Fprintf(stdout, "Stopped there (%s)\n", searched)
		if len(invs) > 0 {
			fmt.Fprintf(stdout, "Checked invariants, but only up to there: %s\n", texts(invs))
		}
		return 0
	}

	code := 0
	switch {
	case !r.Complete:
		code = exitIncomplete
		limit := ""
		switch r.Limit {
		case check.StatesLimit:
			limit = fmt.Sprintf("--max-states=%d", v.maxStates)
		case check.HeapLimit:
			limit = fmt.Sprintf("--max-memory=%.3g", v.maxMemory/gigabyte)
		case check.StepsLimit:
			limit = fmt.Sprintf("--max-steps=%d", v.maxSteps)
		}
		found := ""
		if len(invs) > 0 {
			found = ". No violation so far"
		}
		fmt.Fprintf(stdout, "[incomplete] The search stopped at %s%s (%s)\n", limit, found, searched)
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
			if r.Reached[p.name] != nil {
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
	if len(unchecked) > 0 {
		fmt.Fprintf(stdout, "[warning] Not checked by these names, since an import hides them or gives them a prefix: %s\n", strings.Join(unchecked, ", "))
	}
	if v.stuck {
		fmt.Fprintln(stdout, "[warning] The step is not possible in any state, so only the initial states were checked")
	}
	return code
}

// mistake writes a mistake that shows only in a certain state. It leaves out the trace if it is among those that are
// printed already.
func (v *verification) mistake(w io.Writer, short report.Names, e *check.SpecError, ps []property, printed ...*check.Trace) {
	in := "the step"
	switch {
	case e.Property != "":
		in = "the property " + ps[slices.IndexFunc(ps, func(p property) bool { return p.name == e.Property })].text
	case len(e.Trace.States) == 0:
		in = "the initial action"
	}
	if !slices.ContainsFunc(printed, func(t *check.Trace) bool { return report.Same(t, e.Trace) }) {
		report.Trace(w, short, e.Trace)
	}
	m := (*eval.Mistake)(nil)
	if errors.As(e.Err, &m) && len(m.Done) > 0 {
		what := "the next step"
		if len(e.Trace.States) == 0 {
			what = "the initial action"
		}
		fmt.Fprintf(w, "What %s did before the mistake\n", what)
		short.Events(w, m.Done)
		fmt.Fprintln(w)
	}
	fmt.Fprintf(w, "[failure] %v\n", e.Err)
	if m != nil {
		for _, c := range slices.Backward(m.Calls) {
			fmt.Fprintf(w, "    in %s\n", short.Event(c))
		}
	}
	fmt.Fprintf(w, "    in %s, after %s\n\n", in, count(max(0, len(e.Trace.States)-1), "step"))
}

// group has the properties that share a trace.
type group struct {
	trace      *check.Trace
	properties []property
}

func byTrace(ps []property, traces map[string]*check.Trace) []*group {
	var out []*group
	for _, p := range ps {
		t := traces[p.name]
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
func progress(w io.Writer) func(states, steps int) {
	const every = 5 * time.Second
	last := time.Now()
	return func(states, steps int) {
		if time.Since(last) >= every {
			last = time.Now()
			fmt.Fprintf(w, "%d states so far, up to %d steps\n", states, steps)
		}
	}
}
