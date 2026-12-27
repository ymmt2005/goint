// Package conformance compares goint with Quint.
//
// The files in testdata have what Quint gives for each case, on both of its evaluators and with TLC.
// The command in gen writes them.
package conformance

import (
	"crypto/sha256"
	"encoding/hex"
	"os"
	"path/filepath"
)

// Suite is what Quint gives for the cases.
type Suite struct {
	// Quint is the version that gave the results.
	Quint string `json:"quint"`
	// Cases has the result of each case, for typescript and rust, the evaluators of Quint, and for tlc.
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

// Unknown stands for a value of TLC that is none of the others.
const Unknown = "?"

// Result is a value, or the code of an error. TLC has no codes, so its error is just TLC.
type Result struct {
	Value string `json:"value,omitempty"`
	Error string `json:"error,omitempty"`
}

// Examples is what TLC finds in a directory of examples.
type Examples struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Sources has a hash of each file that the results depend on.
	Sources map[string]string `json:"sources"`
	Checks  []Check           `json:"checks"`
}

// Check is a check of one module or one mutant.
type Check struct {
	Name string `json:"name"`
	// Source is the file with the module.
	Source string `json:"source"`
	Module string `json:"module"`
	// Mutant is the name of a mutant of the module in goint.yaml. It is empty for the module as it is.
	Mutant string `json:"mutant,omitempty"`
	// Holds are invariants that are true in every state.
	Holds []string `json:"holds,omitempty"`
	// Violated is an invariant that is false in some state.
	Violated string `json:"violated,omitempty"`
	// Reached are observations that some state reaches.
	Reached []string `json:"reached,omitempty"`
	// States is the number of different states. 0 stands for unknown.
	States int `json:"states,omitempty"`
}

// HashSources returns a hash of each file in a directory of examples that the results
// depend on.
func HashSources(dir string) (map[string]string, error) {
	out := map[string]string{}
	for _, pattern := range []string{"*.qnt", "*.yaml"} {
		files, err := filepath.Glob(filepath.Join(dir, pattern))
		if err != nil {
			return nil, err
		}
		for _, f := range files {
			b, err := os.ReadFile(f)
			if err != nil {
				return nil, err
			}
			h := sha256.Sum256(b)
			out[filepath.Base(f)] = hex.EncodeToString(h[:])
		}
	}
	return out, nil
}
