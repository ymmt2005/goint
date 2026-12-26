package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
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
	"--main=lazy": {
		"A key is missing. TLC does not look at it once it knows the answer.",
		conformance.Outcome{Status: "failure"},
	},
	"--main=large": {
		"TLC cannot handle numbers of more than 32 bits.",
		conformance.Outcome{OK: true, Status: "ok", States: 11},
	},
	"--main=unbounded": {
		"Quint ignores the assumptions of an instance (docs/quint-issues.md, 12).",
		conformance.Outcome{},
	},
	"--main=no_initial_state": {
		"TLC checks nothing, and calls it ok.",
		conformance.Outcome{},
	},
	"--main=first_in_line": {
		"The result depends on the order in which fold goes through a set. Quint leaves this open.",
		conformance.Outcome{OK: true, Status: "ok", States: 1},
	},
	"--main=leak": {
		"Quint takes a variable for a private one of an instance (docs/quint-issues.md, 9).",
		conformance.Outcome{OK: true, Status: "ok", States: 1},
	},
	"--main=exported_instance": {
		"Quint loses the constants of an exported instance (docs/quint-issues.md, 10).",
		conformance.Outcome{OK: true, Status: "ok", States: 1},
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

// TestFlags checks that goint has every flag of quint verify, or that the document says that it does not.
func TestFlags(t *testing.T) {
	doc, err := os.ReadFile("../../docs/differences.md")
	if err != nil {
		t.Fatal(err)
	}
	b, err := os.ReadFile("../../internal/conformance/testdata/verify.want.json")
	if err != nil {
		t.Fatal(err)
	}
	_, list, _ := strings.Cut(string(doc), "goint does not have these flags:")
	list, _, ok := strings.Cut(list, "It refuses `--temporal`")
	if !ok {
		t.Fatal("the list of the flags is not in the document")
	}
	var want conformance.Verify
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	if len(want.Flags) < 20 {
		t.Fatalf("only %d flags", len(want.Flags))
	}
	var help strings.Builder
	if _, err := parseVerify([]string{"--help"}, &help); !errors.Is(err, flag.ErrHelp) {
		t.Fatal(err)
	}
	for _, f := range want.Flags {
		if f == "help" || f == "version" {
			continue
		}
		has := regexp.MustCompile(`(?m)^ +--?` + f + `\b($|[^-])`).MatchString(help.String())
		listed := strings.Contains(list, "`--"+f+"`")
		if has == listed {
			t.Errorf("--%s: goint has it: %v, and it is in the list of missing flags: %v", f, has, listed)
		}
	}
}

// TestDifferences checks that docs/differences.md has every call that goint judges in another way than Quint.
func TestDifferences(t *testing.T) {
	b, err := os.ReadFile("../../docs/differences.md")
	if err != nil {
		t.Fatal(err)
	}
	for call := range deviations {
		// These are written with quotes there, as in a shell.
		call = strings.NewReplacer("--invariants ", `--invariants ""`, "--step=1 > 2", `--step="1 > 2"`).Replace(call)
		if !strings.Contains(string(b), "`"+call) {
			t.Errorf("%s is missing", call)
		}
	}
}

// TestReadme runs the examples of the README.
func TestReadme(t *testing.T) {
	b, err := os.ReadFile("../../README.md")
	if err != nil {
		t.Fatal(err)
	}
	readme := strings.ReplaceAll(string(b), "\r\n", "\n")
	block := func(start string) string {
		_, rest, ok := strings.Cut(readme, "```"+start)
		if !ok {
			t.Fatalf("there is no block with %q", start)
		}
		text, _, _ := strings.Cut(rest, "```")
		return timing.ReplaceAllString(text, ", TIME)")
	}
	dir := t.TempDir()
	write := func(name, text string) {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	spec, list := block("quint\n"), block("yaml\n")
	verified, checked := block("\n$ goint verify counter.qnt\n"), block("\n$ goint check\n")
	write("counter.qnt", spec)
	if code, stdout, stderr := goint(t, "verify", filepath.Join(dir, "counter.qnt")); code != 1 || timing.ReplaceAllString(stdout, ", TIME)") != verified {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
	write("counter.qnt", strings.Replace(spec, "n < 4", "n < 2", 1))
	write("goint.yaml", list)
	if code, stdout, stderr := goint(t, "check", dir); code != 0 || stdout != checked {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
}

// TestCheckExamples runs the checks of the examples as a user would. TLC gives the same results: see package conformance.
func TestCheckExamples(t *testing.T) {
	code, stdout, stderr := goint(t, "check", "../../examples/oauth")
	if code != 0 || strings.Count(stdout, "[ok] ") < 60 || strings.Contains(stdout, "[warning]") {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
}

var paths = regexp.MustCompile(`testdata[\\/][\w\\/.]+`)

var timing = regexp.MustCompile(`, [\d.]+(µs|ms|s)\)`)

// TestOutput compares everything that goint prints, and its exit code, with testdata. The first line of each
// file has the arguments.
func TestOutput(t *testing.T) {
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
			// Windows has another separator in the paths.
			got = paths.ReplaceAllStringFunc(got, filepath.ToSlash)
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
