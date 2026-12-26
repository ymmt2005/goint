package main

import (
	"encoding/json"
	"os"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
)

// TestParse reads every recorded value. The records are in the canonical form, so they
// must stay as they are.
func TestParse(t *testing.T) {
	b, err := os.ReadFile("../testdata/operators.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var suite conformance.Suite
	if err := json.Unmarshal(b, &suite); err != nil {
		t.Fatal(err)
	}
	for name, results := range suite.Cases {
		for _, r := range results {
			if r.Error != "" || r.Value == conformance.Unknown {
				continue
			}
			if v, err := parse(r.Value); err != nil || v.String() != r.Value {
				t.Errorf("%s: %s becomes %v (%v)", name, r.Value, v, err)
			}
		}
	}
	// Quint has its own order and spaces.
	for in, want := range map[string]string{
		"Set(3, 1,\n  2)":                "Set(1, 2, 3)",
		"Map(2 -> \"b\", 1 -> \"a\")":    `Map(1 -> "a", 2 -> "b")`,
		"{ b: 1, a: C({ x: (1, -2) }) }": "{ a: C({ x: (1, -2) }), b: 1 }",
	} {
		if v, err := parse(in); err != nil || v.String() != want {
			t.Errorf("%s becomes %v (%v), want %s", in, v, err, want)
		}
	}
	for _, in := range []string{"", "Set(1", "1 2", "{ a 1 }"} {
		if v, err := parse(in); err == nil {
			t.Errorf("%q becomes %v", in, v)
		}
	}
}
