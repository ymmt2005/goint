package conformance

import (
	"encoding/json/jsontext"
	"encoding/json/v2"
	"maps"
	"slices"
	"strings"
)

// Traces is what quint test gives for the tests of the module traces.
type Traces struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Tests has what each test gives, by its name.
	Tests map[string]*TraceOf `json:"tests"`
	// Run has the messages of quint run --backend=typescript with ToggleFlags.
	Run []string `json:"run"`
}

// ToggleFlags are the flags for the module toggle.
var ToggleFlags = []string{"--main=toggle", "--max-samples=1", "--max-steps=4", "--invariants", "low", "also"}

// TraceOf is what one test gives.
type TraceOf struct {
	// Messages are those of q::debug, as the evaluator in TypeScript prints them.
	Messages []string `json:"messages"`
	// ITF is the trace that the evaluator in Rust writes, after Canonical.
	ITF jsontext.Value `json:"itf"`
}

// Canonical returns a trace in the format ITF in a form that can be compared. The order of the elements of a set and of a map means nothing, and neither does that of the variables. It
// leaves out the metadata of the trace.
func Canonical(trace []byte) (jsontext.Value, error) {
	var t map[string]any
	if err := json.Unmarshal(trace, &t); err != nil {
		return nil, err
	}
	delete(t, "#meta")
	vars, _ := t["vars"].([]any)
	sorted(vars)
	b, err := json.Marshal(inOrder(t), json.Deterministic(true))
	return b, err
}

func inOrder(v any) any {
	switch v := v.(type) {
	case []any:
		for i := range v {
			v[i] = inOrder(v[i])
		}
	case map[string]any:
		for _, k := range slices.Collect(maps.Keys(v)) {
			v[k] = inOrder(v[k])
			if list, ok := v[k].([]any); ok && (k == "#set" || k == "#map") {
				sorted(list)
			}
		}
	}
	return v
}

func sorted(vs []any) {
	text := func(v any) string {
		b, err := json.Marshal(v, json.Deterministic(true))
		if err != nil {
			panic(err)
		}
		return string(b)
	}
	slices.SortFunc(vs, func(a, b any) int { return strings.Compare(text(a), text(b)) })
}
