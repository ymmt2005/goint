package main

import (
	"os"
	"regexp"
	"strings"
	"testing"
)

// TestVersion checks the text that the release workflow reads.
func TestVersion(t *testing.T) {
	for _, arg := range []string{"--version", "-version", "version"} {
		code, stdout, stderr := goint(t, arg)
		if code != 0 || stderr != "" || !regexp.MustCompile(`^goint \d+\.\d+\.\d+(-dev)?\n$`).MatchString(stdout) {
			t.Errorf("%s: exit code %d\n%s%s", arg, code, stdout, stderr)
		}
	}
}

// TestReleaseNotes checks that a version for a release has notes, since the release workflow needs them.
func TestReleaseNotes(t *testing.T) {
	if strings.Contains(version, "-") {
		t.Skip("no release")
	}
	name := "docs/releases/v" + version + ".md"
	b, err := os.ReadFile("../../" + name)
	if err != nil {
		t.Fatal(err)
	}
	if strings.TrimSpace(string(b)) == "" {
		t.Errorf("%s is empty", name)
	}
	checkLinks(t, name, string(b))
}
