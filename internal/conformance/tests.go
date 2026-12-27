package conformance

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
