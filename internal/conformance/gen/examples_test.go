package main

import (
	"reflect"
	"strings"
	"testing"
)

func TestParseChecks(t *testing.T) {
	got, err := parseChecks("# a comment\n\nm holds\nn -safe  # why\n")
	if want := []expectation{{"m", "holds"}, {"n", "-safe"}}; err != nil || !reflect.DeepEqual(got, want) {
		t.Errorf("got %v, %v", got, err)
	}
	for _, bad := range []string{"m", "m safe", "m +a +b"} {
		if _, err := parseChecks(bad); err == nil {
			t.Errorf("no error for %q", bad)
		}
	}
}

func TestParseMutants(t *testing.T) {
	got, err := parseMutants("# a comment\n\nmutant  two changes\nmodule  m\nbreaks  safe\n- a b\n+ c\n- d\n+ - e\n")
	want := mutant{name: "two changes", module: "m", breaks: "safe", changes: []change{{"a b", "c"}, {"d", "- e"}}}
	if err != nil || len(got) != 1 || !reflect.DeepEqual(got[0], want) {
		t.Fatalf("got %v, %v", got, err)
	}
	if text, err := got[0].apply("x a b d"); err != nil || text != "x c - e" {
		t.Errorf("got %q, %v", text, err)
	}
	for _, text := range []string{"x d", "a b a b d"} {
		if _, err := got[0].apply(text); err == nil {
			t.Errorf("no error for %q", text)
		}
	}
	for bad, part := range map[string]string{
		"mutant x\nmodule m\nbreaks p\n":                "not complete",
		"mutant x\nmodule m\nbreaks p\n- a\n":           "not complete",
		"mutant x\nmodule m\n- a\n+ b\n":                "not complete",
		"+ b\n":                                         "does not follow",
		"mutant x\nmodul m\n":                           "cannot read",
		"mutant x\nmodule m\nbreaks p\n- a\n- b\n+ c\n": "not complete",
	} {
		if _, err := parseMutants(bad); err == nil || !strings.Contains(err.Error(), part) {
			t.Errorf("got %v for %q", err, bad)
		}
	}
}
