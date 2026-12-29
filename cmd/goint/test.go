package main

import (
	"cmp"
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"regexp"
	"slices"
	"strings"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/report"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/sim"
)

const testUsage = `goint test FILE [flags]

Runs the tests of a module. These are its definitions with a name that ends with "Test", with those that it imports. If a test makes
random choices, it runs many times, each time with others.

The flags have the meaning that they have for quint test. The same --seed gives other choices than in Quint.

Exit codes:
  0  every test passed
  1  a test failed, or cannot run, such as when a constant has no value
  2  there is no answer, since the arguments have a mistake, since the spec has one that goint finds before it runs
     a test, such as a wrong name or type, or since there is no test

Flags:
`

// testRun has the arguments of goint test.
type testRun struct {
	file, main string
	match      *regexp.Regexp
	out        traceFiles
	random
}

func parseTest(args []string, help io.Writer) (*testRun, error) {
	t := &testRun{match: regexp.MustCompile("Test$")}
	fs := flag.NewFlagSet("goint test", flag.ContinueOnError)
	fs.StringVar(&t.main, "main", "", "the `module` to test (default: the only one, or the one with the name of the file)")
	fs.Func("match", "run the definitions whose name matches this regular `expression` (default Test$)", func(s string) (err error) {
		if s == "" {
			// It can come from a variable of the shell that is not set. Quint takes the default, too.
			return nil
		}
		t.match, err = regexp.Compile(s)
		return err
	})
	t.random.flags(fs, "how `often` a test with random choices runs")
	t.out.flag(fs, "write a trace of each test to this `file`, in the Informal Trace Format. {test} in the name stands for the name of the test, and {seq} for its number. If a test passes, it is the trace of the first sample")
	files, err := parseFlags(fs, args, testUsage, help)
	if err != nil {
		return nil, err
	}
	if len(files) != 1 {
		return nil, fmt.Errorf("want one file, got %d", len(files))
	}
	t.file = files[0]
	t.random.set(fs)
	return t, nil
}

func test(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	t, err := parseTest(args, stdout)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		fmt.Fprintf(stderr, "goint test: %v\n", err)
		return exitNoAnswer
	}
	failed, err := t.run(ctx, stdout)
	switch {
	case ctx.Err() != nil:
		err = errors.New("interrupted")
		fallthrough
	case err != nil:
		fmt.Fprintln(stderr, err)
		return exitNoAnswer
	case failed:
		return exitNo
	}
	return 0
}

// run writes the result of each test, and then more about those that failed.
func (t *testRun) run(ctx context.Context, w io.Writer) (failed bool, err error) {
	start := time.Now()
	p, err := resolve.LoadWith(t.file, os.ReadFile)
	if err != nil {
		return false, noFile(t.file, err)
	}
	m, err := p.Main(t.main)
	if err != nil {
		return false, err
	}
	tests, others, err := compile.Tests(p, m, t.match.MatchString)
	if err != nil {
		return false, err
	}
	if len(tests) == 0 {
		msg := fmt.Sprintf("the module %s has no test with a name like %v", m.Name, t.match)
		if len(others) > 0 {
			msg += ". These are no tests, since they are temporal, or have parameters or no Boolean value: " + strings.Join(others, ", ")
		}
		return false, errors.New(msg)
	}
	debugs := false
	prepare := func(tests []string) (*core.Program, error) {
		program, err := compile.ForTests(p, m, tests)
		if err == nil {
			var m *exec.Model
			if m, err = exec.New(program, exec.Options{Runs: true, Tests: true}); err == nil {
				debugs = m.Debugs
			}
		}
		return program, err
	}
	// If one test cannot run, for instance since a constant has no value, the others still do.
	able := tests
	broken := map[string]error{}
	program, err := prepare(tests)
	if err != nil {
		able = nil
		for _, name := range tests {
			if _, err := prepare([]string{name}); err != nil {
				broken[name] = err
			} else {
				able = append(able, name)
			}
		}
		program = &core.Program{}
		if len(able) > 0 {
			if program, err = prepare(able); err != nil {
				return false, err
			}
		}
	}
	names := report.NewNames(program)
	var bad []*sim.Result
	samples := 0
	o := sim.Options{Seed: t.seed, Samples: t.samples, Traces: t.out.pattern != ""}
	// wrong is the first error of a file. The results come first.
	var wrong error
	write := func(name, status string, trace *check.Trace) {
		numbered := len(tests) > 1 && !strings.Contains(t.out.pattern, "{test}")
		wrong = cmp.Or(wrong, t.out.write(t.file, status, t.out.path(name, slices.Index(tests, name), numbered), trace))
	}
	messages := false
	err = sim.Test(ctx, program, o, func(r *sim.Result) {
		samples += r.Samples
		if t.out.pattern != "" {
			status := "passed"
			if !r.OK {
				status = "failed"
			}
			write(able[r.Test], status, r.Trace)
		}
		messages = messages || r.Trace != nil && len(r.Trace.Messages) > 0
		if r.OK {
			fmt.Fprintf(w, "ok      %s (%s)\n", able[r.Test], report.Count(r.Samples, "sample"))
			if r.Trace != nil {
				report.Messages(w, r.Trace)
			}
			return
		}
		bad = append(bad, r)
		fmt.Fprintf(w, "failed  %s (sample %d)\n", able[r.Test], r.Samples)
	})
	if err != nil {
		return false, err
	}
	for _, name := range tests {
		if broken[name] != nil {
			fmt.Fprintf(w, "failed  %s (it cannot run)\n", name)
			write(name, "failed", new(check.Trace))
		}
	}
	for _, r := range bad {
		fmt.Fprintf(w, "\n%s\n\n", able[r.Test])
		report.Trace(w, names, r.Trace)
		if r.Err == nil {
			fmt.Fprintln(w, "[failure] [QNT511] The test is false")
		} else {
			report.Failure(w, names, r.Err, "the next step")
		}
		fmt.Fprintf(w, "Repeat it with --match=\"^%s$\" --seed=%#x\n", able[r.Test], r.Seed)
	}
	for _, name := range tests {
		if err := broken[name]; err != nil {
			fmt.Fprintf(w, "\n%s\n\n[failure] %v\n", name, err)
		}
	}
	fmt.Fprintln(w)
	t.out.say(w)
	if debugs && !messages {
		fmt.Fprintln(w, "There is no message of q::debug in the first sample of each test. Another one can have some")
	}
	if len(others) > 0 {
		fmt.Fprintf(w, "[warning] Not run, since they are temporal, or have parameters or no Boolean value: %s\n", strings.Join(others, ", "))
	}
	ran := fmt.Sprintf("%s, %v", report.Count(samples, "sample"), time.Since(start).Round(100*time.Microsecond))
	if n := len(bad) + len(broken); n > 0 {
		fmt.Fprintf(w, "[failure] %d of %s failed (%s)\n", n, report.Count(len(tests), "test"), ran)
		return true, wrong
	}
	fmt.Fprintf(w, "[ok] %s passed (%s)\n", report.Count(len(tests), "test"), ran)
	return false, wrong
}
