package conformance

import (
	"io/fs"
	"path/filepath"
)

// Tests is what quint test gives for the modules of tests.qnt.
type Tests struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Flags are the flags of quint test, without the dashes.
	Flags []string `json:"flags"`
	// Modules has the results by the name of the module.
	Modules map[string]Results `json:"modules"`
}

// Results has the result of each test of a module, by its name and the evaluator.
type Results map[string]map[string]TestResult

// TestResult is the result of a test.
type TestResult struct {
	Passed bool `json:"passed"`
	// Error is the code of the mistake if it failed, or "crash" if the evaluator did not survive.
	Error string `json:"error,omitempty"`
}

// TestModules are the modules of tests.qnt that have tests.
// Each has how often a test with random choices runs.
var TestModules = map[string]string{"tests": "300", "unset": "300", "unsetLimits": "1", "many": "5", "nested": "100", "blocks": "1", "chained": "1", "chainedLimit": "1", "later": "1", "targets": "1", "lacking": "1"}

// Upstream is what quint test gives for the examples of Quint.
type Upstream struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Files has the results by the file and the module. It leaves out modules without tests.
	Files map[string]map[string]Results `json:"files"`
}

const (
	// UpstreamDir has the examples.
	UpstreamDir = "testdata/quint-examples"
	// UpstreamSamples is how often a test with random choices runs.
	UpstreamSamples = "1000"
)

// ExampleNames returns the names of the examples of Quint in a directory: their paths, with slashes on each system.
func ExampleNames(root string) (names []string, err error) {
	err = filepath.WalkDir(root, func(path string, _ fs.DirEntry, err error) error {
		if err != nil || filepath.Ext(path) != ".qnt" {
			return err
		}
		name, err := filepath.Rel(root, path)
		names = append(names, filepath.ToSlash(name))
		return err
	})
	return names, err
}

// ExampleFlags are the flags with which Quint's own script checks its examples. Files without flags are not here.
var ExampleFlags = map[string][]string{
	"classic/distributed/Bakery/bakery.qnt":                             {"--main=verification", "--invariant=correctness"},
	"classic/distributed/ClockSync/clockSync6.qnt":                      {"--main=clock_sync4", "--invariant=skew_inv"},
	"classic/distributed/ConsensusAlgorithm/ConsensusAlg.qnt":           {"--main=badValues"},
	"classic/distributed/ConsensusAlgorithm/KSetAgreementConsensus.qnt": {"--main=KSetBadValues"},
	"classic/distributed/LamportMutex/LamportMutex.qnt":                 {"--main=LamportMutex_3_10", "--init=Init", "--step=Next"},
	"classic/distributed/Paxos/Paxos.qnt":                               {"--main=Paxos_val2_accept3_quorum2"},
	"classic/distributed/ReadersWriters/ReadersWriters.qnt":             {"--main=ReadersWriters_5", "--init=Init", "--step=Next"},
	"classic/distributed/TeachingConcurrency/mutex.qnt":                 {"--invariant=correctness"},
	"classic/distributed/TeachingConcurrency/teaching.qnt":              {"--invariant=correctness"},
	"classic/distributed/TwoPhaseCommit/two_phase_commit.qnt":           {"--main=two_phase_commit_3"},
	"classic/distributed/ewd840/ewd840.qnt":                             {"--main=ewd840_3", "--invariant=TerminationDetection"},
	"classic/sequential/BinSearch/BinSearch.qnt":                        {"--main=BinSearch10"},
	"cosmos/ics20/bank.qnt":                                             {"--main=bankTests"},
	"cosmos/ics20/denomTrace.qnt":                                       {"--main=properChannelsTests"},
	"cosmos/ics20/ics20.qnt":                                            {"--main=ics20Test"},
	"cosmos/ics23/ics23.qnt":                                            {"--main=trees", "--init=Init", "--step=Next"},
	"cosmos/lightclient/Lightclient.qnt":                                {"--main=Lightclient_4_3_correct", "--init=Init", "--step=Next"},
	"cosmos/tendermint/TendermintModels.qnt":                            {"--init=n4_f1::Init", "--step=n4_f1::Next", "--invariant=n4_f1::Agreement"},
	"cosmwasm/zero-to-hero/vote.qnt":                                    {"--main=state"},
	"games/secret-santa/secret_santa.qnt":                               {"--main=quint_team_secret_santa"},
	"puzzles/prisoners/prisoners.qnt":                                   {"--main=prisoners3"},
	"solidity/ERC20/erc20.qnt":                                          {"--main=erc20Tests"},
	"solidity/GradualPonzi/gradualPonzi.qnt":                            {"--main=gradualPonziTest"},
	"solidity/SimplePonzi/simplePonzi.qnt":                              {"--main=simplePonziTest"},
	"spells/BoundedUInt.qnt":                                            {"--main=BoundedUInt8Test"},
}

// ExampleRuns is what quint run gives for the examples, by the file and the evaluator: the word in brackets, or empty if it does not run.
type ExampleRuns struct {
	// Quint is the version of Quint.
	Quint string                       `json:"quint"`
	Files map[string]map[string]string `json:"files"`
}

// ExampleSamples is how often each of them runs.
const ExampleSamples = "100"
