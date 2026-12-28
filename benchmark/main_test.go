//go:build unix

package main

import (
	"context"
	"errors"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"testing/synctest"
	"time"

	"github.com/ymmt2005/goint/internal/conformance"
)

func TestParseProcess(t *testing.T) {
	for line, want := range map[string]process{
		"  12   345  6789 00:01:02\n": {12, 345, 6789, 62 * time.Second},
		"12 345 6789 1:02.50\n":       {12, 345, 6789, 62500 * time.Millisecond},
	} {
		if got, ok := parseProcess(line); !ok || got != want {
			t.Errorf("%q: got %v, %v, want %v", line, got, ok, want)
		}
	}
	for _, line := range []string{"", "12 345 6789", "12 345 6789 -", "PGID PID RSS TIME", "1 2 3 1-02:00:03"} {
		if got, ok := parseProcess(line); ok {
			t.Errorf("%q: got %v", line, got)
		}
	}
}

func TestWatcher(t *testing.T) {
	w := watcher{group: 7, times: map[int]time.Duration{}}
	w.look("7 7 100 00:00:01\n7 8 300 00:00:02\n6 6 9999 00:09:00\n")
	w.look("7 7 150 00:00:03\n7 9 200 00:00:04\n6 6 9999 00:09:00\n")
	// 8 has ended after 2 seconds.
	if got, want := w.usage(), (usage{cpu: 9 * time.Second, memory: 400}); got != want {
		t.Errorf("got %+v, want %+v", got, want)
	}
}

// TestWatch checks that all children of a command count, also those that nobody waits for.
func TestWatch(t *testing.T) {
	run := func(script string) (usage, error) {
		return measure(t.Context(), t.TempDir(), model{states: 7}, gointStates, nil, []string{"sh", "-c", script})
	}
	alone, err := run(`sleep 0.5; echo "No violation found (7 states"`)
	if err != nil {
		t.Fatal(err)
	}
	// alone.memory is that of this test, see run. With the race detector, that is as much as some eight children need, so there are many more.
	many, err := run(`for i in 1 2 3 4 5; do for j in 1 2 3 4 5; do sleep 9 & done; done; sleep 0.5; echo "No violation found (7 states"`)
	if err != nil {
		t.Fatal(err)
	}
	if many.memory < 2*alone.memory {
		t.Errorf("alone: %+v, with 25 children: %+v", alone, many)
	}
	if _, err := run(`echo "No violation found (8 states"`); err == nil {
		t.Error("another number of states is no error")
	}
}

// TestWatchFails checks that there is no result without ps.
func TestWatchFails(t *testing.T) {
	sh, err := exec.LookPath("sh")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", t.TempDir())
	_, err = measure(t.Context(), t.TempDir(), model{states: 7}, gointStates, nil, []string{sh, "-c", `echo "No violation found (7 states"`})
	if err == nil || !strings.Contains(err.Error(), "ps does not list") {
		t.Errorf("got %v", err)
	}
}

// TestUnfinished checks that the list has only examples that exist.
func TestUnfinished(t *testing.T) {
	for _, name := range unfinished {
		if _, err := os.Stat(filepath.Join("../internal/conformance", conformance.UpstreamDir, name)); err != nil {
			t.Error(err)
		}
	}
}

// program is what a program does in a test.
type program struct {
	takes time.Duration
	says  string
	// fails is its exit code, or errWatch.
	fails error
}

type exitCode int

func (c exitCode) ExitCode() int { return int(c) }
func (c exitCode) Error() string { return "exit code " + strconv.Itoa(int(c)) }

// run is a runner. In a bubble of synctest, it takes exactly its time.
func (p program) run(ctx context.Context) (usage, []byte, error) {
	start := time.Now()
	select {
	case <-ctx.Done():
		return usage{wall: time.Since(start)}, nil, errors.Join(ctx.Err(), p.fails)
	case <-time.After(p.takes):
		return usage{wall: time.Since(start)}, []byte(p.says), p.fails
	}
}

func TestCompareExamples(t *testing.T) {
	t.Chdir("..")
	// All others fail with both.
	programs := map[string]map[string]program{
		"goint": {
			"classic/distributed/TeachingConcurrency/mutex.qnt": {takes: 20 * time.Millisecond, says: "No violation found (8 states, up to 2 steps"},
			"tutorials/hello.qnt":                               {takes: 1500 * time.Millisecond, says: "No violation found (1 state, up to 0 steps"},
			"tutorials/repl/kettle.qnt":                         {takes: limit - 1, says: "No violation found (163 states, up to 2 steps"},
			"tutorials/coin.qnt":                                {fails: exitCode(3)},
		},
		"quint": {
			"classic/distributed/TeachingConcurrency/mutex.qnt": {takes: 4 * time.Second, says: "8 distinct states found, 0 states left"},
			"tutorials/hello.qnt":                               {takes: 200 * time.Millisecond, says: "1 distinct states found, 0 states left"},
			"tutorials/coin.qnt":                                {takes: limit + 1, says: "2 distinct states found, 0 states left"},
		},
	}
	run := func(ctx context.Context, _ string, quint bool, _, args []string) (usage, []byte, error) {
		_, name, _ := strings.Cut(filepath.ToSlash(args[2]), conformance.UpstreamDir+"/")
		if quint != (args[0] == "quint") || args[1] != "verify" {
			t.Errorf("%q is a call of Quint: %v", args, quint)
		}
		invariant := slices.ContainsFunc(args, func(a string) bool { return strings.HasPrefix(a, "--invariant=") })
		if !quint && (!slices.Contains(args, "--max-memory=8") || slices.Contains(args, "--no-invariant") == invariant) {
			t.Errorf("wrong flags: %q", args)
		}
		p, ok := programs[args[0]][name]
		if !ok {
			p.fails = exitCode(1)
		}
		return p.run(ctx)
	}
	synctest.Test(t, func(t *testing.T) {
		var out strings.Builder
		if err := compareExamples(t.Context(), &out, run, "", "goint", "quint"); err != nil {
			t.Fatal(err)
		}
		for _, want := range []string{
			"\n| `tutorials/hello.qnt` | 1 | 1.5 s | 0.2 s |\n",
			"\n| `classic/distributed/TeachingConcurrency/mutex.qnt` | 8 | 20 ms | 4.0 s |\n",
			"\n| `tutorials/repl/kettle.qnt` | 163 | 120 s | an error |\n",
			"\nBoth visit all states of 2 examples, and find the same number: goint in 1.5 s, Quint with TLC in 4.2 s.\n",
			"\nBoth refuse 53, ",
			"\nNeither visits all states of these 1 more: tutorials/coin.qnt (goint: too much memory, TLC: too long)\n",
		} {
			if !strings.Contains(out.String(), want) {
				t.Errorf("there is no %q in\n%s", want, &out)
			}
		}
		programs["quint"]["classic/distributed/TeachingConcurrency/mutex.qnt"] = program{says: "9 distinct states found, 0 states left"}
		err := compareExamples(t.Context(), &out, run, "", "goint", "quint")
		if err == nil || !strings.Contains(err.Error(), "goint finds 8 states, and TLC 9") {
			t.Errorf("another number of states gives %v", err)
		}
	})
}

// TestAskLimit checks what ask says at the limit.
func TestAskLimit(t *testing.T) {
	for name, c := range map[string]struct {
		program
		want answer
		err  error
	}{
		"just in time": {program{takes: limit - 1, says: "No violation found (17 states"}, answer{states: 17, wall: limit - 1}, nil},
		"too long":     {program{takes: limit + 1, says: "No violation found (17 states"}, answer{why: tooLong}, nil},
		"without ps":   {program{takes: limit + 1, fails: errWatch}, answer{}, errWatch},
	} {
		t.Run(name, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				run := func(ctx context.Context, _ string, _ bool, _, _ []string) (usage, []byte, error) { return c.run(ctx) }
				got, err := ask(t.Context(), run, "", gointStates, []string{"goint", "verify", "a.qnt"})
				if got != c.want || !errors.Is(err, c.err) {
					t.Errorf("got %+v, %v, want %+v, %v", got, err, c.want, c.err)
				}
			})
		})
	}
}

// TestAsk uses real processes, which know nothing of the clock of synctest.
func TestAsk(t *testing.T) {
	for script, want := range map[string]answer{
		`echo "No violation found (1 state, up to 0 steps"`:   {states: 1},
		`echo "No violation found (17 states, up to 2 steps"`: {states: 17},
		`echo "No violation found (17 states"; exit 1`:        {why: failed},
		`exit 3`: {why: "too much memory"},
		`touch "$TMPDIR/left" && [ -e tmp/left ] && echo "No violation found (2 states"`: {states: 2},
	} {
		dir := t.TempDir()
		got, err := ask(t.Context(), run, dir, gointStates, []string{"sh", "-c", script})
		got.wall = 0
		if err != nil || got != want {
			t.Errorf("%s: got %+v, %v, want %+v", script, got, err, want)
		}
		if _, err := os.Stat(filepath.Join(dir, "tmp")); err == nil {
			t.Errorf("%s: files are left", script)
		}
	}
	for _, script := range []string{"echo nothing", "echo No space left on device; exit 1"} {
		if _, err := ask(t.Context(), run, t.TempDir(), gointStates, []string{"sh", "-c", script}); err == nil {
			t.Errorf("%s: got no error", script)
		}
	}
}

// TestAskWithoutPs checks that a ps that fails is an error of the benchmark, however the program ends.
func TestAskWithoutPs(t *testing.T) {
	bin := t.TempDir()
	if err := os.WriteFile(filepath.Join(bin, "ps"), []byte("#!/bin/sh\nexit 1\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", bin+string(filepath.ListSeparator)+os.Getenv("PATH"))
	for _, script := range []string{`echo "No violation found (17 states"`, "exit 1", "exit 3"} {
		got, err := ask(t.Context(), run, t.TempDir(), gointStates, []string{"sh", "-c", script})
		if !errors.Is(err, errWatch) {
			t.Errorf("%s: got %+v, %v", script, got, err)
		}
	}
}

// TestRunEndsChildren checks that nothing goes on beside the next measurement, neither after a normal end nor after a stop.
func TestRunEndsChildren(t *testing.T) {
	for name, last := range map[string]string{"normal end": "", "stop": "; wait"} {
		t.Run(name, func(t *testing.T) {
			dir := t.TempDir()
			// The pipe ends when the last process that has it is gone.
			pipe := filepath.Join(dir, "pipe")
			if err := syscall.Mkfifo(pipe, 0o600); err != nil {
				t.Fatal(err)
			}
			ctx, stop := context.WithCancel(t.Context())
			defer stop()
			gone := make(chan error, 1)
			go func() {
				f, err := os.Open(pipe)
				if err != nil {
					gone <- err
					return
				}
				defer f.Close()
				if _, err := io.ReadFull(f, make([]byte, len("up\n"))); err != nil {
					gone <- err
					return
				}
				if last != "" {
					stop()
				}
				_, err = io.Copy(io.Discard, f)
				gone <- err
			}()
			_, _, err := run(ctx, dir, false, nil, []string{"sh", "-c", "exec 3>pipe; sleep 60 & echo up >&3" + last})
			if (err != nil) != (last != "") {
				t.Errorf("run gives %v", err)
			}
			select {
			case err := <-gone:
				if err != nil {
					t.Error(err)
				}
			case <-time.After(20 * time.Second):
				t.Error("a child is still alive")
			}
			if _, err := os.Stat(filepath.Join(dir, "tmp")); err == nil {
				t.Error("files are left")
			}
		})
	}
}

// TestStates checks the numbers of the small models with goint alone. The benchmark checks all of them with both.
func TestStates(t *testing.T) {
	dir := t.TempDir()
	goint := filepath.Join(dir, "goint")
	if out, err := exec.Command("go", "build", "-o", goint, "../cmd/goint").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	for _, m := range models[:3] {
		t.Run(m.module+"_"+strconv.Itoa(m.states), func(t *testing.T) {
			file, err := filepath.Abs(filepath.Join("..", m.file))
			if err != nil {
				t.Fatal(err)
			}
			if _, err := measure(t.Context(), dir, m, gointStates, nil, []string{goint, "verify", file, "--main=" + m.module}); err != nil {
				t.Error(err)
			}
		})
	}
}
