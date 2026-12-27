package main

import (
	"bytes"
	"context"
	"encoding/json/v2"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/conformance"
)

// exampleRuns are the examples of Quint for which goint run gives another result than the evaluator of Quint in TypeScript. The result is empty if goint refuses the example.
var exampleRuns = map[string]string{
	"language-features/sets.qnt":     "ok",
	"language-features/generate.qnt": "",
	"tutorials/coin.qnt":             "failure",
}

const (
	initialStates = `stopped at --max-states.* states, up to 0 steps,`
	laterStates   = `stopped at --max-states.* states, up to [123] steps?,`
)

// exampleSearches are the examples that goint verify does not search for three steps within 20,000 states, though Quint lists them as working with Apalache. The text is a regular expression for what goint says.
var exampleSearches = map[string]string{
	"classic/distributed/ClockSync/clockSync6.qnt":                      "The infinite set Int has too many elements",
	"classic/distributed/ConsensusAlgorithm/ConsensusAlg.qnt":           laterStates,
	"classic/distributed/ConsensusAlgorithm/KSetAgreementConsensus.qnt": initialStates,
	"classic/distributed/TeachingConcurrency/teaching.qnt":              initialStates,
	"classic/distributed/ewd426/ewd426.qnt":                             initialStates,
	"cosmos/bank/bankTest.qnt":                                          laterStates,
	"cosmos/ics20/bank.qnt":                                             "The infinite set Int has too many elements",
	"cosmos/ics23/ics23.qnt":                                            initialStates,
	"cosmos/lightclient/Lightclient.qnt":                                "too many elements",
	"cosmos/tendermint/TendermintModels.qnt":                            "The powerset has too many elements",
	"cosmwasm/zero-to-hero/vote.qnt":                                    laterStates,
	"cryptography/utxo/utxo.qnt":                                        laterStates,
	"language-features/generate.qnt":                                    "apalache::generate is not supported",
	"solidity/ERC20/erc20.qnt":                                          laterStates,
	"solidity/GradualPonzi/gradualPonzi.qnt":                            "interrupted",
	"solidity/SimplePonzi/simplePonzi.qnt":                              laterStates,
	"tutorials/coin.qnt":                                                "QNT501",
}

// exampleMistakes are the examples in which goint verify finds a mistake, and so do the simulators of Quint.
var exampleMistakes = []string{"classic/distributed/ReadersWriters/ReadersWriters.qnt", "language-features/integers.qnt"}

var lastStatus = regexp.MustCompile(`(?m)^\[(ok|incomplete|violation|failure|observed|not observed)\]`)

// TestExamples runs all examples of Quint with goint run and goint verify, and gives them to goint typecheck.
func TestExamples(t *testing.T) {
	b, err := os.ReadFile(recorded + "testdata/quint-examples.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want conformance.ExampleRuns
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	doc, err := os.ReadFile("../../docs/differences.md")
	if err != nil {
		t.Fatal(err)
	}
	_, list, _ := strings.Cut(string(doc), "\n## The examples of Quint\n")
	list, _, _ = strings.Cut(list, "\n## ")
	root := recorded + conformance.UpstreamDir
	files := 0
	all := []string{"typecheck"}
	err = filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil || filepath.Ext(path) != ".qnt" {
			return err
		}
		files++
		all = append(all, path)
		name, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		name = filepath.ToSlash(name)
		t.Run(name, func(t *testing.T) {
			quint, ok := want.Files[name]
			if !ok {
				t.Fatal("there is no result of Quint. Run go run ./internal/conformance/gen -only upstream")
			}
			// do returns the status and the output. An example can take forever.
			do := func(timeout time.Duration, args ...string) (string, string) {
				ctx, cancel := context.WithTimeout(t.Context(), timeout)
				defer cancel()
				args = slices.Concat([]string{args[0], path}, args[1:], conformance.ExampleFlags[name])
				var out bytes.Buffer
				run(ctx, args, &out, &out)
				if strings.Contains(out.String(), "no invariant") {
					out.Reset()
					run(ctx, append(args, "--no-invariant"), &out, &out)
				}
				if strings.HasSuffix(out.String(), "interrupted\n") {
					return "endless", out.String()
				}
				all := lastStatus.FindAllStringSubmatch(out.String(), -1)
				if all == nil {
					return "", out.String()
				}
				return all[len(all)-1][1], out.String()
			}
			// timeout is long for all that must end.
			timeout := func(endless bool) time.Duration {
				if endless {
					return time.Second
				}
				return 2 * time.Minute
			}

			expected, differs := exampleRuns[name]
			if !differs {
				expected = quint["typescript"]
			} else if expected == quint["typescript"] {
				t.Error("goint run agrees with Quint now")
			}
			status, out := do(timeout(expected == "endless"), "run", "--max-samples="+conformance.ExampleSamples)
			if status != expected {
				t.Errorf("goint run gives %q, want %q\n%s", status, expected, out)
			}
			if status == "" && !differs && !regexp.MustCompile(`\[QNT404\] Name '(init|step)' not found|has no module`).MatchString(out) {
				t.Errorf("goint refuses it for another reason:\n%s", out)
			}

			reason, stops := exampleSearches[name]
			search, out := do(timeout(reason == "interrupted"), "verify", "--max-steps=3", "--max-states=20000")
			switch {
			case stops:
				if !regexp.MustCompile(reason).MatchString(out) {
					t.Errorf("goint verify does not say %q\n%s", reason, out)
				}
			case slices.Contains(exampleMistakes, name):
				if search != "failure" || status != "failure" {
					t.Errorf("there is no mistake\n%s", out)
				}
			case status == "":
				if search != "" {
					t.Errorf("goint verify runs, but not goint run\n%s", out)
				}
			case search != "ok" && !strings.Contains(out, "stopped at --max-steps"):
				t.Errorf("goint verify does not search it\n%s", out)
			}
			if inList := strings.Contains(list, "`"+name+"`"); inList != (differs || stops) {
				t.Errorf("it is in docs/differences.md: %v", inList)
			}
		})
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if code, stdout, stderr := goint(t, all...); code != 0 || stdout+stderr != "" {
		t.Errorf("goint typecheck: exit code %d\n%s%s", code, stdout, stderr)
	}
	if files != len(want.Files) || files < 77 {
		t.Errorf("there are %d files, and %d results", files, len(want.Files))
	}
}
