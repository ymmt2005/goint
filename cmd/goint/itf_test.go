package main

import (
	"encoding/json/v2"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
)

var debugged = regexp.MustCompile(`(?m)^  debug: (.*)$`)

// TestTraces compares the messages of q::debug and the files of --out-itf with those of Quint.
func TestTraces(t *testing.T) {
	b, err := os.ReadFile(recorded + "testdata/traces.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want conformance.Traces
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	if len(want.Tests) < 7 {
		t.Errorf("only %d tests", len(want.Tests))
	}
	_, stdout, stderr := goint(t, slices.Concat([]string{"run", recorded + "traces.qnt"}, conformance.ToggleFlags)...)
	var run []string
	for _, m := range debugged.FindAllStringSubmatch(stdout, -1) {
		run = append(run, m[1])
	}
	if !slices.Equal(run, want.Run) || len(run) < 10 {
		t.Errorf("goint run has the messages\n  %s\nwant\n  %s\n%s%s", strings.Join(run, "\n  "), strings.Join(want.Run, "\n  "), stdout, stderr)
	}
	for name, w := range want.Tests {
		file := filepath.Join(t.TempDir(), "{test}.itf.json")
		_, stdout, stderr := goint(t, "test", recorded+"traces.qnt", "--main=traces", "--match=^"+name+"$", "--out-itf", file)
		var got []string
		for _, m := range debugged.FindAllStringSubmatch(stdout, -1) {
			got = append(got, m[1])
		}
		if !slices.Equal(got, w.Messages) {
			t.Errorf("%s has the messages\n  %s\nwant\n  %s\n%s%s", name, strings.Join(got, "\n  "), strings.Join(w.Messages, "\n  "), stdout, stderr)
		}
		b, err := os.ReadFile(strings.Replace(file, "{test}", name, 1))
		if err != nil {
			t.Fatal(err)
		}
		itf, err := conformance.Canonical(b)
		if err != nil {
			t.Fatal(err)
		}
		if err := w.ITF.Compact(); err != nil {
			t.Fatal(err)
		}
		if name == "takenBackTest" {
			// Quint does not take back the states.
			if want := `{"states":[],`; !strings.HasPrefix(string(itf), want) || strings.HasPrefix(string(w.ITF), want) {
				t.Errorf("%s has the trace\n%s", name, itf)
			}
			continue
		}
		if name == "assertTest" {
			// The second step is not possible. Quint adds a state without variables for it.
			b := strings.Replace(string(w.ITF), `,{"#meta":{"index":1}}]`, "]", 1)
			if b == string(w.ITF) {
				t.Error("Quint does not add an empty state any more")
			}
			w.ITF = []byte(b)
		}
		if string(itf) != string(w.ITF) {
			t.Errorf("%s has the trace\n%s\nwant\n%s", name, itf, w.ITF)
		}
	}
}

// itfFile is what the tests read of a trace.
type itfFile struct {
	Meta   map[string]string `json:"#meta"`
	Vars   []string          `json:"vars"`
	States []map[string]any  `json:"states"`
	Loop   *int              `json:"loop"`
}

// TestTraceFiles checks which files --out-itf writes, how many states they have, and what goint says about them.
func TestTraceFiles(t *testing.T) {
	for _, c := range []struct {
		// The name of the file follows the last argument.
		args, out string
		// want has the name of each file, with its status and the number of states.
		want string
		says string
	}{
		{"verify verify.qnt --main=counter --invariant=small", "a.b.json", "a.b.json violation 4", "The trace is in "},
		{"verify verify.qnt --main=counter --no-invariant --observation=two", "a.json", "a.json observed 3", "The trace is in "},
		{"verify verify.qnt --main=counter --invariant=positive", "a.json", "", "There is nothing to write"},
		{"verify verify.qnt --main=counter --no-invariant --observation=nine", "a.json", "", "There is nothing to write"},
		{"verify verify.qnt --main=counter --invariant=1/n>0", "a.json", "a.json failure 1", "The trace is in "},
		{"verify verify.qnt --main=random --invariants n!=1 n!=2", "a.b.json", "a.b.json violation 2, a1.b.json violation 2", " traces are in "},
		{"verify verify.qnt --main=random --invariants n!=1 n!=2", "a{seq}_{seq}", "a0_0 violation 2, a1_1 violation 2", " traces are in "},
		{"verify ../../cmd/goint/testdata/jobs.qnt --temporal=may_stop,goes_wrong", "a.json", "a.json violation 1 back to 0, a1.json violation 3 back to 0", " traces are in "},
		{"verify ../../cmd/goint/testdata/jobs.qnt --temporal=mistaken", "a.json", "a.json failure 5", "The trace is in "},
		{"verify ../../cmd/goint/testdata/jobs.qnt --temporal=too_large", "a.json", "", "There is nothing to write"},
		{"run verify.qnt --main=counter --invariant=small", "a.json", "a.json violation 4", "The trace is in "},
		{"run verify.qnt --main=counter --invariant=small --n-traces=3", "a.json", "a0.json violation 4", "The trace is in "},
		{"run verify.qnt --main=counter --no-invariant --observation=two", "a.json", "a.json observed 3", "The trace is in "},
		{"run verify.qnt --main=counter --invariant=1/n>0", "a.json", "a.json failure 1", "The trace is in "},
		{"run verify.qnt --main=counter --invariant=positive --max-samples=5", "a{seq}.json", "a0.json ok 4", "The trace is in "},
		{"run verify.qnt --main=counter --invariant=positive --max-samples=5 --n-traces=2", ".a", "0.a ok 4, 1.a ok 4", " traces are in "},
		{"run verify.qnt --main=counter --invariant=positive --max-samples=5 --max-steps=1 --n-traces=2", "a", "a0 ok 2, a1 ok 2", " traces are in "},
		{"run verify.qnt --main=no_initial_state --no-invariant --max-samples=5", "a", "", "was not possible"},
		{"run ../../cmd/goint/testdata/debug.qnt --main=no_state --no-invariant", "a", "a failure 0", "Before the first state"},
		{"verify ../../cmd/goint/testdata/debug.qnt --main=no_state --no-invariant", "a", "a failure 0", "The trace is in "},
		{"test ../../cmd/goint/testdata/debug.qnt --main=instances", "{test}", "V_innerTest passed 1, W_innerTest passed 1", " traces are in "},
		{"test ../../cmd/goint/testdata/wallet.qnt --main=partly", "{test}", "goodTest passed 1, listsTest failed 0", " traces are in "},
		{"test verify.qnt --main=endless --match=manyTest --max-samples=3", "a.json", "a.json passed 1", "The trace is in "},
		{"test traces.qnt --main=traces --match=oneState|failed", "{test}.json", "failedTest.json failed 2, oneStateTest.json passed 1", " traces are in "},
		{"test traces.qnt --main=traces --match=oneState|failed", "a.json", "a0.json passed 1, a1.json failed 2", " traces are in "},
		{"test traces.qnt --main=traces --match=oneState|failed", "{seq}{test}", "0oneStateTest passed 1, 1failedTest failed 2", " traces are in "},
	} {
		dir := filepath.Join(t.TempDir(), "v1.2")
		if err := os.Mkdir(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		args := strings.Fields(c.args)
		args = slices.Concat([]string{args[0], recorded + args[1]}, args[2:], []string{"--out-itf", filepath.Join(dir, c.out)})
		_, stdout, stderr := goint(t, args...)
		entries, err := os.ReadDir(dir)
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for _, e := range entries {
			b, err := os.ReadFile(filepath.Join(dir, e.Name()))
			if err != nil {
				t.Fatal(err)
			}
			var f itfFile
			if err := json.Unmarshal(b, &f); err != nil {
				t.Fatal(err)
			}
			does := fmt.Sprintf("%s %s %d", e.Name(), f.Meta["status"], len(f.States))
			if f.Loop != nil {
				does += fmt.Sprintf(" back to %d", *f.Loop)
			}
			got = append(got, does)
			if f.Meta["format"] != "ITF" || !strings.HasSuffix(f.Meta["source"], filepath.Base(strings.Fields(c.args)[1])) || len(f.Vars) == 0 && len(f.States) > 0 {
				t.Errorf("%v: %s", args, b)
			}
		}
		if s := strings.Join(got, ", "); s != c.want {
			t.Errorf("%v writes %q, want %q\n%s%s", args, s, c.want, stdout, stderr)
		}
		if !strings.Contains(stdout+stderr, c.says) {
			t.Errorf("%v does not say %q\n%s%s", args, c.says, stdout, stderr)
		}
		// Without the flag, there is nothing about traces.
		if _, stdout, _ := goint(t, args[:len(args)-2]...); strings.Contains(stdout, " trace") {
			t.Errorf("%v: %s", args, stdout)
		}
	}
}

// TestTracesAreEqual checks that the same call writes the same file, and that goint says so if it cannot write.
func TestTracesAreEqual(t *testing.T) {
	dir := t.TempDir()
	var first []byte
	for i := range 4 {
		file := filepath.Join(dir, "a.json")
		goint(t, "run", recorded+"verify.qnt", "--main=random", "--no-invariant", "--seed=1", "--max-samples=50", "--out-itf", file)
		b, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		if i == 0 {
			first = b
		} else if string(b) != string(first) {
			t.Errorf("got\n%s\nwant\n%s", b, first)
		}
	}
	for _, args := range [][]string{
		{"verify", "verify.qnt", "--main=counter", "--invariant=small"},
		{"run", "verify.qnt", "--main=counter", "--invariant=small"},
		{"run", "verify.qnt", "--main=counter", "--invariant=positive"},
		{"test", "traces.qnt", "--main=traces"},
		{"test", "verify.qnt", "--main=endless", "--match=manyTest"},
	} {
		args[1] = recorded + args[1]
		code, stdout, stderr := goint(t, append(args, "--out-itf", filepath.Join(dir, "no", "a.json"))...)
		if code != exitNoAnswer || !strings.Contains(stderr, filepath.Join(dir, "no", "a")) {
			t.Errorf("%v: exit code %d\n%s%s", args, code, stdout, stderr)
		}
	}
	// The results of the tests are there in any case.
	_, stdout, _ := goint(t, "test", recorded+"traces.qnt", "--main=traces", "--out-itf", filepath.Join(dir, "no", "a.json"))
	if !strings.Contains(stdout, "Repeat it with --match=\"^failedTest$\"") || !strings.Contains(stdout, "[failure] 3 of ") {
		t.Errorf("there is no report:\n%s", stdout)
	}
	if code, _, stderr := goint(t, "verify", recorded+"verify.qnt", "--main=counter", "--out-itf="); code != exitNoAnswer || !strings.Contains(stderr, "no name of a file") {
		t.Errorf("exit code %d, %s", code, stderr)
	}
	if code, _, stderr := goint(t, "run", recorded+"verify.qnt", "--main=counter", "--n-traces=6", "--max-samples=5"); code != exitNoAnswer || !strings.Contains(stderr, "--n-traces=6") {
		t.Errorf("exit code %d, %s", code, stderr)
	}
}

// TestDebugInRuns checks whose messages goint run shows, and that goint verify shows none.
func TestDebugInRuns(t *testing.T) {
	path := filepath.Join(t.TempDir(), "d.qnt")
	text := `module d {
  var n: int
  action init = n' = q::debug("start", 0)
  action step = { nondet k = Set(1, 2).oneOf() n' = n + q::debug("choice", k) }
  invariant small = q::debug("checked", n) < 4
  invariant positive = q::debug("other", n) >= 0
  observation high = q::debug("seen", n) > 100
  invariant mistaken = q::debug("divisor", n - 1) < 9 and 1 / (n + 5) >= 0 and (n < 2 or 1 / 0 == 1)
}
`
	if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct{ args, want, not string }{
		{"run --invariant=positive --max-steps=2", "The first sample (--seed=", "small"},
		{"run --invariant=small", "debug: checked", "The first sample"},
		{"run --invariant=mistaken", "debug: divisor", "The first sample"},
		{"verify --invariant=small", "[violation] small", "debug"},
		{"verify --invariant=positive --max-steps=2", "[incomplete]", "debug"},
		{"verify --invariant=mistaken", "[failure]", "debug"},
	} {
		args := strings.Fields(c.args)
		_, stdout, stderr := goint(t, slices.Concat([]string{args[0], path}, args[1:])...)
		if !strings.Contains(stdout, c.want) || strings.Contains(stdout, c.not) {
			t.Errorf("%s must say %q and not %q\n%s%s", c.args, c.want, c.not, stdout, stderr)
		}
		// Each state has the messages of the step to it, and of the invariants there.
		for state, text := range strings.Split("\n"+stdout, "\nState ")[1:] {
			if strings.Contains(text, "in full") || args[0] == "verify" {
				break
			}
			if n := strings.Count(text, "debug: choice"); n != min(state, 1) {
				t.Errorf("%s: %d choices in state %s", c.args, n, text)
			}
		}
	}
}
