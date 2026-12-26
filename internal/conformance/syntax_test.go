package conformance

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/syntax"
)

func compareTrees(t *testing.T, path string, want Tree) {
	t.Helper()
	source, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	f, err := syntax.Parse(path, string(source))
	if err != nil {
		t.Fatal(err)
	}
	got := TreeOf(f.Modules)
	for name, want := range want {
		// The output of Quint also has the modules of other files.
		if got[name] == nil && strings.Contains(string(source), "module "+name+" ") {
			t.Errorf("goint has no module %s", name)
		}
		if got[name] != nil {
			for _, l := range without(want, got[name]) {
				t.Errorf("only Quint has in %s: %s", name, l)
			}
		}
	}
	for name, got := range got {
		if want[name] == nil {
			t.Errorf("Quint has no module %s", name)
		}
		for _, l := range without(got, want[name]) {
			t.Errorf("only goint has in %s: %s", name, l)
		}
	}
}

// without returns the first few lines that are in a and not in b.
func without(a, b []string) []string {
	var out []string
	for _, l := range a {
		if !slices.Contains(b, l) && len(out) < 10 {
			out = append(out, l)
		}
	}
	return out
}

// TestSyntax compares the trees of the specs here with those of Quint.
func TestSyntax(t *testing.T) {
	b, err := os.ReadFile("testdata/syntax.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var suite Syntax
	if err := json.Unmarshal(b, &suite); err != nil {
		t.Fatal(err)
	}
	if len(suite.Trees) == 0 || len(suite.Refused) == 0 {
		t.Fatal("the suite has no cases")
	}
	for file, want := range suite.Trees {
		t.Run(file, func(t *testing.T) { compareTrees(t, file, want) })
	}
	texts, err := RefusedTexts("refused.txt")
	if err != nil {
		t.Fatal(err)
	}
	for _, text := range texts {
		want, ok := suite.Refused[text]
		if !ok {
			t.Errorf("not recorded: %s", text)
		}
		if _, err := syntax.Parse("text", text); (err != nil) != want {
			t.Errorf("%s\nQuint refuses it: %v. goint: %v", text, want, err)
		}
	}
}

// TestSyntaxCorpus compares with the output of quint parse for the files in a directory that
// the variable GOINT_TREES names: x.qnt with x.json.
func TestSyntaxCorpus(t *testing.T) {
	dir := os.Getenv("GOINT_TREES")
	if dir == "" {
		t.Skip("GOINT_TREES is not set")
	}
	files, err := filepath.Glob(dir + "/*.qnt")
	if err != nil || len(files) == 0 {
		t.Fatal("no files: ", err)
	}
	for _, path := range files {
		t.Run(filepath.Base(path), func(t *testing.T) {
			b, err := os.ReadFile(strings.TrimSuffix(path, ".qnt") + ".json")
			if err != nil {
				t.Fatal(err)
			}
			want, err := TreeOfQuint(b)
			if err != nil {
				t.Fatal(err)
			}
			compareTrees(t, path, want)
		})
	}
}
