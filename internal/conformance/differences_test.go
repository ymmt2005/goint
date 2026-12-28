package conformance

import (
	"os"
	"strings"
	"testing"
)

// TestDifferences checks that docs/differences.md has every case in which goint differs from Quint on purpose, and that the specs
// in it are those of the cases.
func TestDifferences(t *testing.T) {
	read := func(name string) string {
		b, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		return strings.ReplaceAll(string(b), "\r\n", "\n")
	}
	doc := read("../../docs/differences.md")
	check := func(name string) {
		if !strings.Contains(doc, "`"+name+"`") {
			t.Errorf("%s is missing", name)
		}
	}
	for name := range deviations {
		check(name)
	}
	for name := range tlcDeviations {
		check(name)
	}
	for name := range typeDeviations {
		check(name)
	}
	for name := range otherTypes {
		check(name)
	}
	for name := range effectDeviations {
		check(name)
	}
	for name := range otherCodes {
		check(name)
	}
	for name := range otherCalls {
		check(name)
	}
	for call := range temporalDifferences {
		// It has the file, the module and the property.
		words := strings.Fields(call)
		if name := words[2]; words[1] == "broken_ewd426" {
			// All of its properties are the same case.
			check(words[1])
		} else {
			check(name)
		}
	}
	// The text is inside a definition there.
	if text := "def g(x: b): Box[b] = Set(x) [1]"; !strings.Contains(validText, text) || !strings.Contains(doc, "`"+text+"`") {
		t.Error("the text that only goint accepts is missing")
	}
	cases := read("types.txt") + read("effects.txt")
	specs := strings.Split(doc, "```quint\n")[1:]
	if len(specs) == 0 {
		t.Error("there is no spec")
	}
	for _, rest := range specs {
		spec, _, _ := strings.Cut(rest, "  ```")
		if spec = strings.ReplaceAll(strings.TrimPrefix(spec, "  "), "\n  ", "\n"); !strings.Contains(cases, "\n"+spec) {
			t.Errorf("no case has this spec:\n%s", spec)
		}
	}
}
