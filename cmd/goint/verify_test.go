package main

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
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
		"Quint checks nothing, and says that all is well (docs/quint-issues.md, 8).",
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
		"Quint makes two copies of the variable, and TLC stops since one of them has no value (docs/quint-issues.md, 31).",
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
		"Quint ignores the assumptions of an instance (docs/quint-issues.md, 2).",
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
		"Quint takes a variable for a private one of an instance (docs/quint-issues.md, 14).",
		conformance.Outcome{OK: true, Status: "ok", States: 1},
	},
	"--main=exported_instance": {
		"Quint loses the constants of an exported instance (docs/quint-issues.md, 28).",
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

// TestFlags checks that goint has every flag of the same command of Quint, or that the document says that it does not.
func TestFlags(t *testing.T) {
	doc, err := os.ReadFile("../../docs/differences.md")
	if err != nil {
		t.Fatal(err)
	}
	b, err := os.ReadFile(recorded + "testdata/verify.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want conformance.Verify
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	if b, err = os.ReadFile(recorded + "testdata/types.want.json"); err != nil {
		t.Fatal(err)
	}
	var types conformance.Types
	if err := json.Unmarshal(b, &types); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		command string
		flags   []string
		// The list of the missing flags is between these.
		from, to string
		// least is how many flags there must be, or else the record is wrong.
		least int
	}{
		{"verify", want.Flags, "goint does not have these flags:", "The section about temporal properties", 8},
		{"run", readRuns(t).Flags, "`goint run` does not have these flags:", "The same `--seed`", 8},
		{"test", readTests(t).Flags, "goint does not have the flags", "of `quint test`", 8},
		{"typecheck", types.Flags, "`goint typecheck` does not have the flag", "of `quint typecheck`", 3},
	} {
		if len(c.flags) < c.least {
			t.Fatalf("%s: only %d flags", c.command, len(c.flags))
		}
		_, list, _ := strings.Cut(string(doc), c.from)
		list, _, ok := strings.Cut(list, c.to)
		if !ok {
			t.Fatalf("%s: the list of the flags is not in the document", c.command)
		}
		_, help, _ := goint(t, c.command, "--help")
		for _, f := range c.flags {
			if f == "help" || f == "version" {
				continue
			}
			has := regexp.MustCompile(`(?m)^ +--?` + f + `\b($|[^-])`).MatchString(help)
			if listed := strings.Contains(list, "`--"+f+"`"); has == listed {
				t.Errorf("%s --%s: goint has it: %v, and it is in the list of missing flags: %v", c.command, f, has, listed)
			}
		}
	}
}

// TestDifferences checks that docs/differences.md has every call that goint judges in another way than Quint.
func TestDifferences(t *testing.T) {
	b, err := os.ReadFile("../../docs/differences.md")
	if err != nil {
		t.Fatal(err)
	}
	_, tests, _ := strings.Cut(string(b), "\n## Tests\n")
	tests, _, _ = strings.Cut(tests, "\n## ")
	all, rust, ok := strings.Cut(tests, "\nRust, which `quint test` uses")
	if !ok {
		t.Fatal("there is no table for Rust")
	}
	for _, table := range []struct {
		name, text string
		tests      []string
	}{
		{"all of Quint", all, slices.Concat(slices.Collect(maps.Keys(testDeviations)), noTests)},
		{"Rust", rust, rustDiffers(t)},
	} {
		for _, name := range table.tests {
			if !strings.Contains(table.text, "`"+strings.TrimPrefix(name, "q::")+"`") {
				t.Errorf("%s is missing in the table for %s", name, table.name)
			}
		}
		// The others there would be no differences.
		for _, m := range regexp.MustCompile(`(?m)^\| ([^|]*):`).FindAllStringSubmatch(table.text, -1) {
			for _, n := range regexp.MustCompile("`(\\w+Test)`").FindAllStringSubmatch(m[1], -1) {
				if !slices.ContainsFunc(table.tests, func(s string) bool { return strings.TrimPrefix(s, "q::") == n[1] }) {
					t.Errorf("%s is no difference to %s", n[1], table.name)
				}
			}
		}
	}
	for call, d := range runDeviations {
		if words := strings.Split(d.reason, "`"); len(words) > 2 {
			call = words[1]
		}
		if !strings.Contains(string(b), "`"+call+"`") {
			t.Errorf("%s is missing", call)
		}
	}
	for call := range deviations {
		// These are written with quotes there, as in a shell.
		call = strings.NewReplacer("--invariants ", `--invariants ""`, "--step=1 > 2", `--step="1 > 2"`).Replace(call)
		if !strings.Contains(string(b), "`"+call) {
			t.Errorf("%s is missing", call)
		}
	}
}

// TestCharts checks that the charts of the README have the numbers of the table in benchmark/README.md.
func TestCharts(t *testing.T) {
	readme, err := os.ReadFile("../../README.md")
	if err != nil {
		t.Fatal(err)
	}
	benchmark, err := os.ReadFile("../../benchmark/README.md")
	if err != nil {
		t.Fatal(err)
	}
	times, memory := map[string][]string{}, map[string][]string{}
	for _, row := range regexp.MustCompile("(?m)^\\| `\\w+` \\| \\d+ \\| ([a-zA-Z ]+) \\| ([\\d.]+) s \\| [\\d.]+ s \\| (\\d+) MB").FindAllStringSubmatch(string(benchmark), -1) {
		name := strings.Replace(row[1], "the same with a small heap", "Quint with TLC, small heap", 1)
		times[name], memory[name] = append(times[name], row[2]), append(memory[name], row[3])
	}
	if len(times) != 3 {
		t.Fatalf("the table has %d programs", len(times))
	}
	for name := range times {
		for _, numbers := range [][]string{times[name], memory[name]} {
			if line := fmt.Sprintf("line %q [%s]", name, strings.Join(numbers, ", ")); !strings.Contains(string(readme), line) {
				t.Errorf("no chart has %s", line)
			}
		}
	}
}

// TestTemporalChart does the same for the chart about temporal properties.
func TestTemporalChart(t *testing.T) {
	readme, err := os.ReadFile("../../README.md")
	if err != nil {
		t.Fatal(err)
	}
	benchmark, err := os.ReadFile("../../benchmark/README.md")
	if err != nil {
		t.Fatal(err)
	}
	var processes, goint, tlc []string
	for _, row := range regexp.MustCompile("(?m)^\\| `lock(\\d+)` \\| ([\\d.]+) s \\| (?:more than )?([\\d.]+) s \\|$").FindAllStringSubmatch(string(benchmark), -1) {
		processes, goint, tlc = append(processes, strconv.Quote(row[1])), append(goint, row[2]), append(tlc, row[3])
	}
	if len(processes) == 0 {
		t.Fatal("there is no table")
	}
	for name, numbers := range map[string][]string{`x-axis "Processes that share a lock"`: processes, `line "goint"`: goint, `line "Quint with TLC"`: tlc} {
		if line := fmt.Sprintf("%s [%s]", name, strings.Join(numbers, ", ")); !strings.Contains(string(readme), line) {
			t.Errorf("no chart has %s", line)
		}
	}
}

// TestUnclear has answers that are right although goint could not look at the fairness. goint verify and goint check have to say so, and why. A spec for this would need GBs of memory.
func TestUnclear(t *testing.T) {
	var out strings.Builder
	f := &findings{
		v:     &verification{maxMemory: 2 * gigabyte},
		q:     &question{temporal: []property{{condition: 2, text: "served"}, {condition: 3, text: "other"}, {condition: 4, text: "last"}}},
		found: &check.Result{Temporal: map[int]*check.Answer{2: {Unclear: true}, 3: {}, 4: {Unclear: true, Limit: check.HeapLimit}}},
		w:     &out,
	}
	f.warnings(false)
	want := []string{
		"[warning] goint could not find out whether the fairness that served assumes is always possible, since this is too large. ",
		"[warning] goint could not find out whether the fairness that last assumes is always possible, since the search stopped at --max-memory=2. ",
	}
	check := func(command, space string) {
		t.Helper()
		lines := strings.SplitAfter(out.String(), "\n")
		if len(lines) != 3 || !strings.HasPrefix(lines[0], space+want[0]) || !strings.HasPrefix(lines[1], space+want[1]) {
			t.Errorf("%s: %q", command, lines)
		}
	}
	check("goint verify", "")
	out.Reset()
	f.v.writeWarnings(&out)
	check("goint check", "    ")
}

// TestFull checks that goint check runs a model again without the others if the memory was not enough, also if this only left a question about the fairness open.
func TestFull(t *testing.T) {
	for _, c := range []struct {
		r    *check.Result
		full bool
	}{
		{&check.Result{}, false},
		{&check.Result{Limit: check.StatesLimit}, false},
		{&check.Result{Limit: check.HeapLimit}, true},
		{&check.Result{Temporal: map[int]*check.Answer{2: {}, 3: {Unclear: true}}}, false},
		{&check.Result{Temporal: map[int]*check.Answer{2: {}, 3: {Unclear: true, Limit: check.HeapLimit}}}, true},
	} {
		if got := isFull(c.r); got != c.full {
			t.Errorf("%+v: %t", c.r, got)
		}
	}
}

// TestLimitAfterAllStates has a search that found all states, and came to a limit with the temporal properties. What goint knows about the states stays true then.
func TestLimitAfterAllStates(t *testing.T) {
	report := func(change func(v *verification, r *check.Result)) (int, string) {
		var out strings.Builder
		v := &verification{maxMemory: 2 * gigabyte}
		r := &check.Result{
			Complete: true, Limit: check.HeapLimit, Stepped: true, Violated: map[int]*check.Trace{}, Reached: map[int]*check.Trace{},
			Temporal: map[int]*check.Answer{4: {Unfair: &check.Trace{}}},
		}
		change(v, r)
		f := &findings{v: v, found: r, w: &out, searched: "9 states", q: &question{
			invariants: []property{{condition: 2, text: "few"}}, observations: []property{{condition: 3, text: "many"}},
			temporal: []property{{condition: 4, text: "served"}, {condition: 5, text: "large"}},
		}}
		code, err := f.report()
		if err != nil {
			t.Fatal(err)
		}
		return code, out.String()
	}
	const stopped = "[incomplete] The search stopped at --max-memory=2. No violation so far (9 states)\n"
	const open = "No answer for these temporal properties, since the search stopped at --max-memory=2: large\n"
	const unreached = "[warning] No state reaches these observations: many\n"
	const warning = "[warning] served assumes a fairness that is not possible any more"
	for name, c := range map[string]struct {
		change func(v *verification, r *check.Result)
		code   int
		want   string
	}{
		"holds": {
			func(*verification, *check.Result) {}, exitIncomplete, stopped + "These hold: few, served\n" + open + unreached + warning,
		},
		"no state reaches an observation": {
			func(v *verification, _ *check.Result) { v.observations = []string{"many"} }, exitNo,
			"[not observed] No reachable state satisfies many (9 states)\nThese hold: few, served\n" + open + warning,
		},
		"a violation": {
			func(v *verification, r *check.Result) {
				v.observations = []string{"many"}
				r.Temporal[5], r.Temporal[4] = &check.Answer{Violated: &check.Trace{Loop: &check.Loop{}, States: [][]value.Value{{}}, Steps: [][]exec.Event{nil}}}, nil
			}, exitNo, "Found a violation (9 states)\nThese hold: few\n" + strings.ReplaceAll(open, "large", "served") + unreached,
		},
		"not all states": {
			func(_ *verification, r *check.Result) { r.Complete, r.Temporal = false, nil }, exitIncomplete,
			stopped + "If a list or a set in the state grows without end, more memory does not help\nChecked invariants: few\n" + strings.ReplaceAll(open, "large", "served, large") + "Observations not reached so far: many\n",
		},
	} {
		if code, got := report(c.change); code != c.code || !strings.Contains(got, c.want) {
			t.Errorf("%s: exit code %d and\n%s\nwant %d and\n%s", name, code, got, c.code, c.want)
		}
	}
}

// TestCheckExamples runs the checks of the examples as a user would. TLC gives the same results: see package conformance.
func TestCheckExamples(t *testing.T) {
	code, stdout, stderr := goint(t, "check", "../../examples/...")
	if code != 0 || strings.Count(stdout, "[ok] ") < 63 || !strings.Contains(stdout, "login_design: mutant") || strings.Contains(stdout, "[warning]") {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
}

var testPaths = regexp.MustCompile(`testdata[\\/][\w\\/.]+`)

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
			got = testPaths.ReplaceAllStringFunc(got, filepath.ToSlash)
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

// TestSecondNames checks that another name for an operator is the same operator, also if its argument is an action. quint verify crashes for these.
func TestSecondNames(t *testing.T) {
	for _, step := range []string{
		"other(n' = n + 1)",
		"another(n' = n + 1)",
		"{ action local = first local(n' = n + 1) }",
		"{ action local = other local(n' = n + 1) }",
		"{ action local = first action more = local more(n' = n + 1) }",
		"both(other, n' = n + 1)",
		"all { n < 3, otherAssign(n, n + 1) }",
		"all { n < 3, passOn(n, n + 1) }",
		"all { n < 3, passOnLocally(n, n + 1) }",
		"all { n < 3, passOnTwice(n, n + 1) }",
		"all { n < 3, give(otherAssign, n, n + 1) }",
	} {
		path := filepath.Join(t.TempDir(), "names.qnt")
		text := `module names {
  var n: int
  action first(a) = all { n < 3, a }
  action other = first
  action another = other
  action both(f, a) = f(a)
  action assignTo(v, e) = v' = e
  action otherAssign = assignTo
  action passOn(v, e) = otherAssign(v, e)
  action passOnLocally(v, e) = { action local = otherAssign local(v, e) }
  action passAgain = passOn
  action passOnTwice(v, e) = passAgain(v, e)
  action give(f, v, e) = f(v, e)
  action init = n' = 0
  action step = ` + step + `
  invariant small = n < 3
}
`
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		for _, command := range []string{"verify", "run"} {
			if _, stdout, stderr := goint(t, command, path); !strings.Contains(stdout, "[violation] small: false after 3 steps") {
				t.Errorf("%s with the step %s:\n%s%s", command, step, stdout, stderr)
			}
		}
	}
}

// TestSpread checks which arguments belong to --invariants.
func TestSpread(t *testing.T) {
	for _, c := range [][2]string{
		{"a.qnt --invariants x y", "a.qnt --invariants=x --invariants=y"},
		{"--invariants x y a.qnt", "--invariants=x --invariants=y a.qnt"},
		{"-invariants x --max-steps 5 a.qnt", "--invariants=x --max-steps 5 a.qnt"},
		{"--invariants x a.qnt y", "--invariants=x a.qnt y"},
		{"--invariants --max-steps 5 a.qnt", "--max-steps 5 a.qnt"},
		{"--invariants x --invariants y a.qnt", "--invariants=x --invariants=y a.qnt"},
		{"--invariants=x y a.qnt", "--invariants=x y a.qnt"},
		{"--invariants x -- --invariants y", "--invariants=x -- --invariants y"},
	} {
		if got := strings.Join(spread(strings.Fields(c[0])), " "); got != c[1] {
			t.Errorf("%s: got %s, want %s", c[0], got, c[1])
		}
	}
}

// TestInterrupted checks that a command that is stopped says so, and gives no result.
func TestInterrupted(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	for _, args := range []string{"verify testdata/wallet.qnt --main=wallet --no-invariant", "run testdata/wallet.qnt --main=wallet --no-invariant", "test testdata/wallet.qnt --main=wallet",
		"typecheck testdata/wallet.qnt", "check testdata/good", "generate testdata/data --root testdata/data -check"} {
		var stdout, stderr bytes.Buffer
		code := run(ctx, strings.Fields(args), &stdout, &stderr)
		if code != exitNoAnswer || strings.Contains(stdout.String(), "[ok]") || !strings.HasSuffix(stderr.String(), "interrupted\n") {
			t.Errorf("%s: exit code %d\n%s%s", args, code, stdout.String(), stderr.String())
		}
	}
}

// TestDoubleDash looks at --, which ends the flags of each command.
func TestDoubleDash(t *testing.T) {
	for _, c := range [][2]string{
		{"-- -a.qnt -b.qnt", "-a.qnt -b.qnt"},
		{"a.qnt -- -b.qnt -main=x", "a.qnt -b.qnt -main=x"},
		{"-main=m a.qnt -- b.qnt -c.qnt", "a.qnt b.qnt -c.qnt"},
		{"-main m -- -a.qnt -- -b.qnt", "-a.qnt -- -b.qnt"},
		{"a.qnt -main=m b.qnt", "a.qnt b.qnt"},
		{"a.qnt --", "a.qnt"},
	} {
		fs := flag.NewFlagSet("", flag.ContinueOnError)
		fs.String("main", "", "")
		got, err := parseFlags(fs, strings.Fields(c[0]), "", io.Discard)
		if err != nil || strings.Join(got, " ") != c[1] {
			t.Errorf("%s: %q, %v", c[0], got, err)
		}
	}
}

// TestLimitText checks that a message can name every limit.
func TestLimitText(t *testing.T) {
	v := &verification{maxStates: 5, maxSteps: 6, maxMemory: 7 * gigabyte}
	var got []string
	for l := check.NoLimit + 1; l <= check.StoreLimit; l++ {
		got = append(got, v.limitText(l))
	}
	if want := []string{"--max-states=5", "--max-memory=7", "--max-steps=6", "the most values of a variable that goint can number"}; !slices.Equal(got, want) {
		t.Errorf("got %q, want %q", got, want)
	}
}
