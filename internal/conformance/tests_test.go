package conformance

import (
	"os"
	"testing"

	"github.com/ymmt2005/goint/internal/syntax"
)

// TestTestModules checks that Quint runs all tests of tests.qnt, except those of lib, which the others import.
func TestTestModules(t *testing.T) {
	text, err := os.ReadFile("tests.qnt")
	if err != nil {
		t.Fatal(err)
	}
	f, err := syntax.Parse("tests.qnt", string(text))
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range f.Modules {
		if m.Name == "lib" || TestModules[m.Name] != "" {
			continue
		}
		for _, d := range m.Decls {
			if d.Qualifier == "run" {
				t.Errorf("TestModules does not have module %s, with the test %s", m.Name, d.Name)
			}
		}
	}
}
