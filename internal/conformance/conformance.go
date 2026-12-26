// Package conformance compares goint with Quint.
//
// The files in testdata have what Quint gives for each case, on both of its backends.
// The command in gen writes them.
package conformance

// Suite is what Quint gives for the cases.
type Suite struct {
	// Quint is the version that gave the results.
	Quint string `json:"quint"`
	// Cases has the result of each backend for each case.
	Cases map[string]map[string]Result `json:"cases"`
}

// Models is what TLC finds in the models of models.qnt.
type Models struct {
	// Quint is the version of Quint.
	Quint  string           `json:"quint"`
	Models map[string]Model `json:"models"`
}

// Model is what TLC finds in a model.
type Model struct {
	// States is the number of different states.
	States int `json:"states"`
	// Holds says of each property whether it is true in every state.
	Holds map[string]bool `json:"holds"`
}

// Result is a value, or the code of an error.
type Result struct {
	Value string `json:"value,omitempty"`
	Error string `json:"error,omitempty"`
}
