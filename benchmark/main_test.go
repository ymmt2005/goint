//go:build unix

package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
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
	many, err := run(`for n in 1 2 3 4 5 6 7 8; do sleep 9 & done; sleep 0.5; echo "No violation found (7 states"`)
	if err != nil {
		t.Fatal(err)
	}
	if many.memory < 2*alone.memory {
		t.Errorf("alone: %+v, with eight children: %+v", alone, many)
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

func TestAsk(t *testing.T) {
	for script, want := range map[string]answer{
		`echo "No violation found (1 state, up to 0 steps"`:   {states: 1},
		`echo "No violation found (17 states, up to 2 steps"`: {states: 17},
		`echo "No violation found (17 states"; exit 1`:        {why: failed},
		`exit 3`: {why: "too much memory"},
		`touch "$TMPDIR/left"; sleep 9; echo "(1 state"`: {why: tooLong},
	} {
		dir := t.TempDir()
		got, err := ask(t.Context(), dir, time.Second, gointStates, []string{"sh", "-c", script})
		got.wall = 0
		if err != nil || got != want {
			t.Errorf("%s: got %+v, %v, want %+v", script, got, err, want)
		}
		if _, err := os.Stat(filepath.Join(dir, "tmp")); err == nil {
			t.Errorf("%s: files are left", script)
		}
	}
	for _, script := range []string{"echo nothing", "echo No space left on device; exit 1"} {
		if _, err := ask(t.Context(), t.TempDir(), time.Second, gointStates, []string{"sh", "-c", script}); err == nil {
			t.Errorf("%s: got no error", script)
		}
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
