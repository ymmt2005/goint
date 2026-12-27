package main

import (
	"encoding/json"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
)

// testDeviations are the tests of tests.qnt for which goint gives another result than the TypeScript evaluator of Quint.
var testDeviations = map[string]struct {
	reason string
	want   conformance.TestResult
}{
	"nestTest":               {"Quint cannot choose from tuples of tuples", conformance.TestResult{Passed: true}},
	"passedTest":             {"Quint runs an action that is an argument before the body, and only once", conformance.TestResult{Passed: true}},
	"mapToFewPairsTest":      {"the same as nestTest, for maps to tuples", conformance.TestResult{Passed: true}},
	"mapToPairsTest":         {"Quint cannot choose from maps to tuples. For goint, this set is a large one", conformance.TestResult{Error: "QNT511"}},
	"pairOfMapsTest":         {"the same as mapToPairsTest, for tuples of maps", conformance.TestResult{Error: "QNT511"}},
	"pairOfPairsTest":        {"the same as mapToPairsTest, for tuples of tuples", conformance.TestResult{Error: "QNT511"}},
	"andRunTest":             {"a run is no condition, so the manual does not allow it in and", conformance.TestResult{Error: "QNT200"}},
	"andLastTest":            {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"orRunTest":              {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"impliesRunTest":         {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"equalRunTest":           {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"notEqualRunTest":        {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"iffRunTest":             {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"notActionRunTest":       {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"notRunTest":             {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"ifRunTest":              {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"forallRunTest":          {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"existsRunTest":          {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"setRunTest":             {"the same as andRunTest", conformance.TestResult{Error: "QNT200"}},
	"hiddenIntTest":          {"the condition is true without the elements of Int, as in TLC", conformance.TestResult{Passed: true}},
	"argumentCoinTest":       {"for the same reason as passedTest, Quint makes the choice of the argument once, and goint in each use", conformance.TestResult{Error: "QNT511"}},
	"argumentActionCoinTest": {"the same as argumentCoinTest", conformance.TestResult{Error: "QNT511"}},
	"argumentLocalCoinTest":  {"the same as argumentCoinTest", conformance.TestResult{Error: "QNT511"}},
	"argumentOfOtherTest":    {"the same as argumentCoinTest", conformance.TestResult{Error: "QNT511"}},
	"lambdaCoinTest":         {"the same as argumentCoinTest", conformance.TestResult{Error: "QNT511"}},
	"localRunCoinTest":       {"Quint keeps the result of a local run", conformance.TestResult{Error: "QNT511"}},
	"laterUseTest":           {"Quint gives a local value that of the first use, which here is in a later state", conformance.TestResult{Error: "QNT502"}},
	"placeValueTest":         {"the same as laterUseTest", conformance.TestResult{Passed: true}},
	"earlyValueTest":         {"the same as laterUseTest", conformance.TestResult{Error: "QNT502"}},
	"unusedValueTest":        {"the same as laterUseTest", conformance.TestResult{Error: "QNT508"}},
	"anyLeavesTest":          {"a then that fails leaves its state behind in Quint", conformance.TestResult{Passed: true}},
	"localRunTest":           {"Quint keeps the result of a local run", conformance.TestResult{Passed: true}},
	"emptyMapTest":           {"Quint gives the second part the number for the maps, though a choice of the only map takes none", conformance.TestResult{Passed: true}},
	"emptyLargeMapTest":      {"the same as emptyMapTest", conformance.TestResult{Passed: true}},
	"laterValueTest":         {"Quint keeps the first value inside a block that gives an operator", conformance.TestResult{Passed: true}},
	"innerInstanceTest":      {"Quint in TypeScript goes on with the constants of another instance", conformance.TestResult{Passed: true}},
	"instanceBlockTest":      {"the same as laterValueTest", conformance.TestResult{Passed: true}},
	"laterBlockTest":         {"the same as laterValueTest", conformance.TestResult{Passed: true}},
	"laterLocalTest":         {"the same as laterValueTest", conformance.TestResult{Passed: true}},
	"laterElementTest":       {"the same as laterValueTest", conformance.TestResult{Passed: true}},
	"targetTest":             {"Quint reads a variable that is an argument, although the body assigns to it", conformance.TestResult{Passed: true}},
	"targetInsideTest":       {"the same as targetTest", conformance.TestResult{Passed: true}},
	"targetNamesTest":        {"the same as targetTest", conformance.TestResult{Passed: true}},
	"targetLocalNamesTest":   {"the same as targetTest", conformance.TestResult{Passed: true}},
	"targetKeptTest":         {"the same as targetTest", conformance.TestResult{Passed: true}},
	"nameTest":               {"Quint cannot use a built-in operator by its name", conformance.TestResult{Passed: true}},
	"setInRecordTest":        {"goint lists a set that is a part of another value, so it is a large one", conformance.TestResult{Error: "QNT511"}},
}

// noTests are definitions that goint does not run, since they are no tests. Quint fails, crashes or ignores them.
var noTests = []string{"tempTest", "defTest", "paramTest", "q::paramTest"}

var (
	testLine    = regexp.MustCompile(`(?m)^(ok|failed)  +(\S+) \(`)
	testFailure = regexp.MustCompile(`(?m)^\[failure\] .*?\[(QNT\d+)\]`)
)

// resultsOf runs goint test, and returns the result of each test that ran.
func resultsOf(t *testing.T, args ...string) (results map[string]conformance.TestResult, stdout, stderr string) {
	t.Helper()
	_, stdout, stderr = goint(t, append([]string{"test", "--seed=1"}, args...)...)
	results = map[string]conformance.TestResult{}
	for _, m := range testLine.FindAllStringSubmatch(stdout, -1) {
		r := conformance.TestResult{Passed: m[1] == "ok"}
		if !r.Passed {
			_, text, _ := strings.Cut(stdout, "\n"+m[2]+"\n\n")
			code := testFailure.FindStringSubmatch(text)
			if code == nil {
				t.Fatalf("goint does not say why %s failed:\n%s", m[2], stdout)
			}
			r.Error = code[1]
		}
		results[m[2]] = r
	}
	return results, stdout, stderr
}

// TestTestLikeQuint compares goint test with quint test. If the evaluators of Quint differ, goint must agree with the one in TypeScript. To accept either
// would hide a bug of goint that one of them has too.
func TestTestLikeQuint(t *testing.T) {
	want := readTests(t)
	seen := map[string]bool{}
	for module, samples := range conformance.TestModules {
		got, stdout, stderr := resultsOf(t, recorded+"tests.qnt", "--main="+module, "--max-samples="+samples)
		if len(got) == 0 {
			t.Fatalf("%s: no tests ran\n%s%s", module, stdout, stderr)
		}
		for name, results := range want.Modules[module] {
			seen[name] = true
			g, ran := got[name]
			d, deviates := testDeviations[name]
			agrees := g == results["typescript"]
			switch {
			case slices.Contains(noTests, name):
				if ran || !regexp.MustCompile(`Not run.*[ ,]`+name+`\b`).MatchString(stdout) {
					t.Errorf("%s: goint must say that it does not run it", name)
				}
			case !ran:
				t.Errorf("%s: goint does not run it", name)
			case deviates && agrees:
				t.Errorf("%s: Quint agrees now, so this is no deviation any more", name)
			case deviates && g != d.want:
				t.Errorf("%s: got %+v, want %+v, because %s", name, g, d.want, d.reason)
			case !deviates && !agrees:
				t.Errorf("%s: got %+v, but Quint %s gives %+v", name, g, want.Quint, results)
			}
			delete(got, name)
		}
		for name := range got {
			t.Errorf("only goint runs %s", name)
		}
	}
	for name := range testDeviations {
		if !seen[name] {
			t.Errorf("there is no test %s", name)
		}
	}
}

// TestUpstream compares goint test with quint test for the examples of Quint.
func TestUpstream(t *testing.T) {
	want := readUpstream(t)
	tests := 0
	for file, modules := range want.Files {
		for module, results := range modules {
			t.Run(file+"/"+module, func(t *testing.T) {
				got, stdout, stderr := resultsOf(t, recorded+conformance.UpstreamDir+"/"+file, "--main="+module, "--max-samples="+conformance.UpstreamSamples)
				for name, r := range results {
					// Quint adds the modules to the name of a test that comes from an instance.
					short := name
					for _, ok := got[short]; !ok; _, ok = got[short] {
						_, after, more := strings.Cut(short, "::")
						if !more {
							break
						}
						short = after
					}
					g, ran := got[short]
					delete(got, short)
					if _, ok := r["typescript"]; !ok && !ran && r["rust"].Error == "crash" {
						// It is no test, but only Rust notices.
						continue
					}
					tests++
					if g != r["typescript"] {
						t.Errorf("%s: got %+v, want %+v\n%s%s", name, g, r["typescript"], stdout, stderr)
					}
				}
				for name := range got {
					t.Errorf("only goint runs %s", name)
				}
			})
		}
	}
	if tests < 50 {
		t.Errorf("only %d tests", tests)
	}
}

// rustDiffers returns the names of the tests for which goint agrees with the TypeScript evaluator, but not with the one in Rust, which quint test uses
// without a flag.
func rustDiffers(t *testing.T) []string {
	var out []string
	add := func(results conformance.Results) {
		for name, r := range results {
			rust, ran := r["rust"]
			_, deviates := testDeviations[name]
			if ran && !deviates && !slices.Contains(noTests, name) && rust.Passed != r["typescript"].Passed {
				out = append(out, name[strings.LastIndex(name, ":")+1:])
			}
		}
	}
	for _, results := range readTests(t).Modules {
		add(results)
	}
	for _, modules := range readUpstream(t).Files {
		for _, results := range modules {
			add(results)
		}
	}
	return out
}

func readTests(t *testing.T) conformance.Tests {
	b, err := os.ReadFile(recorded + "testdata/tests.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var out conformance.Tests
	if err := json.Unmarshal(b, &out); err != nil {
		t.Fatal(err)
	}
	return out
}

func readUpstream(t *testing.T) conformance.Upstream {
	b, err := os.ReadFile(recorded + "testdata/upstream.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var out conformance.Upstream
	if err := json.Unmarshal(b, &out); err != nil {
		t.Fatal(err)
	}
	return out
}

// TestSeed checks that the seed of a failure repeats it in one sample, that it does not matter how many processors there are, and that
// other seeds give other choices.
func TestSeed(t *testing.T) {
	failed := regexp.MustCompile(`(?m)^failed  reachTest \(sample (\d+)\)`)
	repeat := regexp.MustCompile(`--seed=(0x[0-9a-f]+)`)
	args := []string{"test", recorded + "tests.qnt", "--main=tests", "--match=^reachTest$"}
	trace := func(out string) string {
		_, out, _ = strings.Cut(out, "\nreachTest\n")
		out, _, _ = strings.Cut(out, "\nRepeat it")
		return out
	}
	samples := map[string]bool{}
	for _, seed := range []string{"1", "20", "300", "4000", "0xffffffffffffffff"} {
		_, first, _ := goint(t, append(args, "--seed="+seed, "--max-samples=1000")...)
		m := failed.FindStringSubmatch(first)
		if m == nil {
			t.Fatalf("it did not fail:\n%s", first)
		}
		samples[m[1]] = true
		for range 5 {
			if _, again, _ := goint(t, append(args, "--seed="+seed, "--max-samples=1000")...); trace(again) != trace(first) {
				t.Fatalf("the same seed gives something else:\n%s\n%s", first, again)
			}
		}
		_, one, _ := goint(t, append(args, "--seed="+repeat.FindStringSubmatch(first)[1])...)
		if !strings.Contains(one, "failed  reachTest (sample 1)") || trace(one) != trace(first) {
			t.Errorf("the seed of the failure does not repeat it:\n%s\n%s", first, one)
		}
	}
	if len(samples) < 2 {
		t.Error("the seed makes no difference")
	}
}

// TestEmptyFlags checks what an empty text for a flag does, as from a variable of the shell that is not set. It is the same as without the flag, or an error, and never something else.
func TestEmptyFlags(t *testing.T) {
	flags := regexp.MustCompile(`(?m)^  -([a-z-]+) `)
	for _, args := range [][]string{
		{"test", "testdata/wallet.qnt", "--main=attempts", "--seed=1"},
		{"run", "testdata/wallet.qnt", "--main=wallet", "--seed=1", "--max-samples=10", "--no-invariant"},
		{"verify", "testdata/wallet.qnt", "--main=wallet", "--no-invariant", "--max-steps=3"},
	} {
		_, help, _ := goint(t, args[0], "--help")
		names := flags.FindAllStringSubmatch(help, -1)
		if len(names) < 4 {
			t.Fatalf("%s: found only the flags %v in the help:\n%s", args[0], names, help)
		}
		for _, name := range names {
			// The flag itself must not be there with a value.
			rest := slices.DeleteFunc(slices.Clone(args), func(arg string) bool { return strings.HasPrefix(arg, "--"+name[1]+"=") })
			code, stdout, _ := goint(t, append(rest, "--"+name[1]+"=")...)
			if code == exitNoAnswer {
				continue
			}
			wantCode, want, _ := goint(t, rest...)
			if stdout, want = timing.ReplaceAllString(stdout, ""), timing.ReplaceAllString(want, ""); code != wantCode || stdout != want {
				t.Errorf("%s --%s=: exit code %d, want %d\n%s\nwant:\n%s", args[0], name[1], code, wantCode, stdout, want)
			}
		}
	}
}
