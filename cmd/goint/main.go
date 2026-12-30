// Command goint checks specs in the language Quint.
package main

import (
	"context"
	"fmt"
	"io"
	"os"
	"os/signal"
	"runtime/debug"
	"runtime/metrics"
	"syscall"
	"time"
)

// The exit codes.
const (
	// exitNo means that goint knows the answer, and it is no: an invariant is false, or no state reaches an observation. For goint typecheck, a mistake in a spec is this answer.
	exitNo = 1
	// exitNoAnswer is for wrong arguments, a file that is not there, an interrupt, and in the commands that run a spec for a mistake in it. A script that
	// expects a violation must not take these for one.
	exitNoAnswer = 2
	// exitIncomplete is for a search that found nothing before it stopped at a limit.
	exitIncomplete = 3
)

const usage = `goint checks specs in the language Quint.

Usage:
  goint check [PATH...] [flags]      check the models and variants that goint.yaml lists, and the mutants in the specs
  goint generate [PATH...] [flags]   write the data for tests that goint.yaml lists: cases and histories
  goint verify FILE [flags]          check the invariants of a module in every state
  goint run FILE [flags]             check the invariants of a module on random ways
  goint test FILE [flags]            run the tests of a module
  goint typecheck FILE...            look for mistakes in syntax, names, types and effects

goint COMMAND --help lists the flags, and goint --version prints the version.
`

func main() {
	if os.Getenv("GOGC") == "" {
		go tuneGC()
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	// After the first signal, the next one ends the program at once.
	context.AfterFunc(ctx, stop)
	os.Exit(run(ctx, os.Args[1:], os.Stdout, os.Stderr))
}

// tuneGC makes the garbage collector run less often than usual while the heap is small, since a search makes much garbage.
// The states stay in memory, so a large search would need several times as much for nothing.
func tuneGC() {
	const garbage = 1 << 30
	live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	last := 0
	for {
		metrics.Read(live)
		percent := 400
		if n := live[0].Value.Uint64(); n > 0 {
			percent = int(max(100, min(400, garbage*100/n)))
		}
		if percent != last {
			debug.SetGCPercent(percent)
			last = percent
		}
		time.Sleep(20 * time.Millisecond)
	}
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	if len(args) == 0 {
		fmt.Fprint(stderr, usage)
		return exitNoAnswer
	}
	switch args[0] {
	case "check":
		return checkSuites(ctx, args[1:], stdout, stderr)
	case "generate":
		return generate(ctx, args[1:], stdout, stderr)
	case "run":
		return simulate(ctx, args[1:], stdout, stderr)
	case "test":
		return test(ctx, args[1:], stdout, stderr)
	case "typecheck":
		return typecheck(ctx, args[1:], stdout, stderr)
	case "verify":
		return verify(ctx, args[1:], stdout, stderr)
	case "version", "-version", "--version":
		fmt.Fprintln(stdout, "goint "+version)
		return 0
	case "help", "-h", "-help", "--help":
		fmt.Fprint(stdout, usage)
		return 0
	}
	fmt.Fprintf(stderr, "goint: there is no command %q\n\n%s", args[0], usage)
	return exitNoAnswer
}
