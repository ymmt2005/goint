package main

import (
	"encoding/json"
	"os"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
)

// runDeviations are the calls of goint run that give another result than the TypeScript evaluator of Quint.
var runDeviations = map[string]struct {
	// reason starts with the call in docs/differences.md, if that has another one for the same difference.
	reason string
	want   conformance.RunOutcome
}{
	"--main=counter --invariant=positive, n < 9":                           {list, fine},
	"--main=counter --invariant=positive, small":                           {list, small},
	"--main=counter --invariant=positive, Set(1, 2).contains(n) or n >= 0": {list, fine},
	"--main=counter --invariant=(n < 9 or n > 1) and n >= 0, (n < 9)":      {list, fine},
	"--main=counter --invariant=(n < 9 or n > 1) and n >= 0, (n < 3)":      {list, conformance.RunOutcome{Status: "violation", Violated: "(n < 3)"}},
	"--main=counter --invariant=positive,":                                 {list, fine},
	"--main=counter --invariant=positive, // the first (, one\n small":     {list, small},
	"--main=counter --invariants positive, n < 9":                          {list, fine},
	"--main=counter --invariants positive, small":                          {list, small},
	"--main=counter --invariant=positive --invariant=small":                {"`--main=counter --invariant=\"positive, small\"`: goint accepts the flag twice", small},
	"--main=plain":                                      {"Quint checks nothing", refused},
	"--main=prefixed":                                   {"Quint checks nothing", refused},
	"--main=hidden":                                     {"Quint checks nothing", refused},
	"--main=mistaken_observation":                       {"Quint checks no invariant", refused},
	"--main=ring":                                       {"Quint rounds towards zero", conformance.RunOutcome{OK: true, Status: "ok", Shortest: 20, Longest: 20}},
	"--main=exported_instance":                          {"Quint loses the constants of an exported instance (docs/quint-issues.md, 10)", conformance.RunOutcome{OK: true, Status: "ok", Shortest: 20, Longest: 20}},
	"--main=first_in_line":                              {"Each tool has its own order of a set", conformance.RunOutcome{OK: true, Status: "ok", Shortest: 20, Longest: 20}},
	"--main=choose":                                     {"the simulators of Quint do not have chooseSome", conformance.RunOutcome{OK: true, Status: "ok", Shortest: 2, Longest: 2}},
	"--main=choose --invariant=n != 7":                  {"`--main=choose`", conformance.RunOutcome{Status: "violation", Violated: "n != 7"}},
	"--main=no_initial_state":                           {"there is no state, so nothing was checked", refused},
	"--main=unbounded":                                  {"Quint ignores an assume that is false", refused},
	"--main=random --init=mayFail --invariant=below":    {"`--main=random --init=mayFail`: a sample without a state has no steps to count", conformance.RunOutcome{OK: true, Status: "ok", Shortest: 20, Longest: 20}},
	"--main=counter --invariants 1 / (n - 2) < 9 n < 2": {"`--main=counter --invariants \"1 / (n - 2) < 9\" \"n < 2\"`: a violation counts more than a mistake in the same state", conformance.RunOutcome{Status: "violation", Violated: "n < 2"}},
	"--main=counter --invariant=positive --step=stay.then(stay)": {"`--main=counter --step=\"stay.then(stay)\"`: then goes through a state in which nothing checks the invariants", refused},
}

const list = "`--main=counter --invariant=\"positive, small\"`: quint run does not take a list, but quint verify does"

var (
	refused = conformance.RunOutcome{}
	small   = conformance.RunOutcome{Status: "violation", Violated: "small"}
	fine    = conformance.RunOutcome{OK: true, Status: "ok", Missing: "nine", Shortest: 3, Longest: 3}
)

var (
	runViolated = regexp.MustCompile(`(?m)^\[violation\] (.+): false after`)
	runMissing  = regexp.MustCompile(`(?m)^\[warning\] No sample reached these observations: (.+)$`)
	runSteps    = regexp.MustCompile(`(?m)^Steps in a sample: (\d+) to (\d+),`)
)

func readRuns(t *testing.T) conformance.Run {
	b, err := os.ReadFile(recorded + "testdata/run.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var out conformance.Run
	if err := json.Unmarshal(b, &out); err != nil {
		t.Fatal(err)
	}
	return out
}

// TestRunLikeQuint compares goint run with quint run.
func TestRunLikeQuint(t *testing.T) {
	quintSays := readRuns(t)
	for _, call := range conformance.RunCalls {
		name := strings.Join(call, " ")
		t.Run(name, func(t *testing.T) {
			quint, ok := quintSays.Calls[name]["typescript"]
			if !ok {
				t.Fatal("there is no result of Quint. Run go run ./internal/conformance/gen -only runs")
			}
			want := quint
			if d, ok := runDeviations[name]; ok {
				if want = d.want; want == quint {
					t.Error("this is no deviation any more")
				}
			}
			code, stdout, stderr := goint(t, append([]string{"run", recorded + "verify.qnt"}, call...)...)
			got := conformance.RunOutcome{OK: code == 0, Status: conformance.StatusOf(stdout)}
			if m := runViolated.FindStringSubmatch(stdout); m != nil {
				got.Violated = strings.ReplaceAll(m[1], ", ", " ")
			}
			if m := runMissing.FindStringSubmatch(stdout); m != nil {
				got.Missing = strings.ReplaceAll(m[1], ", ", " ")
			}
			if m := runSteps.FindStringSubmatch(stdout); m != nil && got.Status == "ok" {
				got.Shortest, _ = strconv.Atoi(m[1])
				got.Longest, _ = strconv.Atoi(m[2])
			}
			if got != want {
				t.Errorf("got %+v, want %+v\n%s%s", got, want, stdout, stderr)
			}
			if got.Status == "" && stderr == "" {
				t.Error("the call fails without a word")
			}
		})
	}
	for name := range runDeviations {
		if _, ok := quintSays.Calls[name]; !ok {
			t.Errorf("there is no call %s", name)
		}
	}
}
