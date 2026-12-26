package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/suite"
)

const recorded = "../../internal/conformance/"

// goint runs a command, and returns its exit code and what it prints.
func goint(t *testing.T, args ...string) (code int, stdout, stderr string) {
	t.Helper()
	var out, errOut bytes.Buffer
	code = run(t.Context(), args, &out, &errOut)
	return code, out.String(), errOut.String()
}

var (
	foundStates = regexp.MustCompile(`\((\d+) states?, `)
	missing     = regexp.MustCompile(`(?m)^\[warning\] No state reaches these observations: (.+)$`)
)

// deviations are the calls that goint judges in another way than Quint, with the reason.
var deviations = map[string]struct {
	why  string
	want conformance.Outcome
}{
	"--main=counter --invariant=positive --invariant=small": {
		"Quint refuses the second --invariant.",
		conformance.Outcome{Status: "violation"},
	},
	"--main=counter --invariant=positive --observation=two --search-observations": {
		"Quint refuses the two together. goint always looks for the observations of the module, unless there is an --observation.",
		conformance.Outcome{OK: true, Status: "observed"},
	},
	"--main=counter --invariant=": {
		"Quint checks nothing, and says that all is well (docs/quint-issues.md, 24).",
		conformance.Outcome{},
	},
	"--main=counter --invariants ": {
		"The same.",
		conformance.Outcome{},
	},
	"--main=plain": {
		"goint refuses to check nothing, unless there is --no-invariant.",
		conformance.Outcome{},
	},
	"--main=prefixed":             {"The same.", conformance.Outcome{}},
	"--main=hidden":               {"The same.", conformance.Outcome{}},
	"--main=mistaken_observation": {"The same.", conformance.Outcome{}},
	"--main=counter --step=1 > 2": {
		"TLC refuses a step that is a constant. goint warns that no step is possible.",
		conformance.Outcome{OK: true, Status: "ok", States: 1},
	},
	"--main=member": {
		"Quint makes two copies of the variable, and TLC stops since one of them has no value (docs/quint-issues.md, 11).",
		conformance.Outcome{Status: "violation"},
	},
	"--main=mistaken_observation --no-invariant": {
		"goint always looks for the observations of the module, and so finds a mistake in one.",
		conformance.Outcome{Status: "failure"},
	},
	"--main=mistaken_observation --no-invariant --search-observations": {
		"Quint first says that there is no violation, and then finds the mistake.",
		conformance.Outcome{Status: "failure"},
	},
	"--main=counter --invariant=positive --max-steps=1": {
		"TLC ignores the limit.",
		conformance.Outcome{Status: "incomplete"},
	},
}

// TestVerifyLikeQuint compares goint verify with quint verify --backend=tlc.
func TestVerifyLikeQuint(t *testing.T) {
	b, err := os.ReadFile(recorded + "testdata/verify.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var quintSays conformance.Verify
	if err := json.Unmarshal(b, &quintSays); err != nil {
		t.Fatal(err)
	}
	for _, call := range conformance.VerifyCalls {
		name := strings.Join(call, " ")
		t.Run(name, func(t *testing.T) {
			quint, ok := quintSays.Calls[name]
			if !ok {
				t.Fatal("there is no result of Quint. Run go run ./internal/conformance/gen -only verify")
			}
			want := quint
			if d, ok := deviations[name]; ok {
				if want = d.want; want == quint {
					t.Error("this is no deviation any more")
				}
			}
			code, stdout, stderr := goint(t, append([]string{"verify", recorded + "verify.qnt"}, call...)...)
			got := conformance.Outcome{OK: code == 0, Status: conformance.StatusOf(stdout)}
			if m := foundStates.FindStringSubmatch(stdout); m != nil && (got.Status == "ok" || got.Status == "not observed") {
				got.States, _ = strconv.Atoi(m[1])
			}
			// Without this flag, Quint does not look for them.
			if m := missing.FindStringSubmatch(stdout); m != nil && strings.Contains(name, "--search-observations") {
				got.Missing = strings.ReplaceAll(m[1], ", ", " ")
			}
			if got != want {
				t.Errorf("got %+v, want %+v\n%s%s", got, want, stdout, stderr)
			}
			if got.Status == "" && stderr == "" {
				t.Error("the call fails without a word")
			}
		})
	}
	for name := range deviations {
		if _, ok := quintSays.Calls[name]; !ok {
			t.Errorf("there is no call %s", name)
		}
	}
}

var module = regexp.MustCompile(`(?m)^module (\w+)`)

// TestVerifyExamples runs the checks of the examples as a user would. TLC gives the same results: see package conformance.
func TestVerifyExamples(t *testing.T) {
	const dir = "../../examples/oauth/"
	files, err := filepath.Glob(dir + "*.qnt")
	if err != nil {
		t.Fatal(err)
	}
	home := map[string]string{}
	for _, f := range files {
		b, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range module.FindAllStringSubmatch(string(b), -1) {
			home[m[1]] = f
		}
	}
	list, err := suite.Read(dir + "goint.yaml")
	if err != nil {
		t.Fatal(err)
	}
	n := 0
	test := func(module, invariant string, want int, words string) {
		n++
		args := []string{"verify", home[module], "--main=" + module}
		if invariant != "" {
			args = append(args, "--invariant="+invariant)
		}
		code, stdout, stderr := goint(t, args...)
		if code != want || !strings.Contains(stdout, words) || invariant == "" && strings.Contains(stdout, "[warning]") {
			t.Errorf("%v: exit code %d, want %d with %q\n%s%s", args, code, want, words, stdout, stderr)
		}
	}
	for _, m := range list.Models {
		if m.Holds() {
			test(m.Module, "", 0, "[ok] ")
		}
		for _, inv := range m.Keeps {
			test(m.Module, inv, 0, "[ok] ")
		}
		for _, inv := range m.Breaks {
			test(m.Module, inv, 1, "[violation] "+inv+":")
		}
	}
	if n < 20 {
		t.Errorf("there are only %d checks", n)
	}
}

var timing = regexp.MustCompile(`, [\d.]+(µs|ms|s)\)`)

// TestVerifyOutput compares everything that goint verify prints, and its exit code, with testdata. The first line of each
// file has the arguments.
func TestVerifyOutput(t *testing.T) {
	files, err := filepath.Glob("testdata/*.txt")
	if err != nil || len(files) == 0 {
		t.Fatal("there are no cases", err)
	}
	for _, f := range files {
		t.Run(strings.TrimSuffix(filepath.Base(f), ".txt"), func(t *testing.T) {
			b, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			first, _, _ := strings.Cut(string(b), "\n")
			args := strings.Split(strings.TrimPrefix(first, "$ goint "), " ")
			code, stdout, stderr := goint(t, args...)
			got := first + "\n" + timing.ReplaceAllString(stdout, ", TIME)") + stderr + "exit code " + strconv.Itoa(code) + "\n"
			// Windows has another separator in the positions.
			got = strings.ReplaceAll(got, filepath.FromSlash("testdata/"), "testdata/")
			if got == string(b) {
				return
			}
			if os.Getenv("UPDATE") != "" {
				if err := os.WriteFile(f, []byte(got), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			t.Errorf("got:\n%s\nwant:\n%s", got, b)
		})
	}
}
