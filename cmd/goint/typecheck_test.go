package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/conformance"
)

// TestImportOfNothing checks that an import of a file that is not there is a mistake in the spec. The end of the message comes from the system, so TestOutput cannot have it.
func TestImportOfNothing(t *testing.T) {
	const file = "testdata/typecheck/imports_nothing.qnt"
	for _, args := range [][]string{{file}, {file, "testdata/typecheck/library.qnt"}, {"testdata/typecheck/library.qnt", file}} {
		code, stdout, stderr := goint(t, append([]string{"typecheck"}, args...)...)
		if code != exitNo || stdout != "" || !strings.Contains(stderr, "imports_nothing.qnt:2:3: [QNT013] ") || strings.Count(stderr, "\n") != 1 {
			t.Errorf("%v: exit code %d\n%s%s", args, code, stdout, stderr)
		}
	}
}

// TestLinesOfMistakes checks that every mistake is one line with a place and a code, for the wrong specs of the conformance suite.
func TestLinesOfMistakes(t *testing.T) {
	form := regexp.MustCompile(`^.*\bspec\.qnt:[1-9]\d*:[1-9]\d*: \[QNT\d{3}\] \S.*$`)
	path := filepath.Join(t.TempDir(), "spec.qnt")
	wrong := 0
	for _, file := range []string{"types.txt", "effects.txt"} {
		specs, err := conformance.Specs(recorded + file)
		if err != nil {
			t.Fatal(err)
		}
		for _, s := range specs {
			if err := os.WriteFile(path, []byte(s.Text), 0o644); err != nil {
				t.Fatal(err)
			}
			code, stdout, stderr := goint(t, "typecheck", path)
			if stdout != "" || (code == 0) != (stderr == "") || code > exitNo {
				t.Errorf("%s: exit code %d\n%s%s", s.Name, code, stdout, stderr)
			}
			if code == 0 {
				continue
			}
			wrong++
			for l := range strings.Lines(stderr) {
				if !form.MatchString(strings.TrimSuffix(l, "\n")) {
					t.Errorf("%s: %s", s.Name, l)
				}
			}
		}
	}
	if wrong < 200 {
		t.Errorf("only %d wrong specs", wrong)
	}
}
