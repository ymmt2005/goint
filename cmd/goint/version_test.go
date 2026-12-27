package main

import (
	"regexp"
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
