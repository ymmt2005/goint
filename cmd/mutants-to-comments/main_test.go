package main

import (
	"bytes"
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/suite"
	"github.com/ymmt2005/goint/internal/syntax"
)

// converted writes files, runs the program on the lists, and returns the files after that.
func converted(t *testing.T, files map[string]string, lists ...string) (code int, output string, after map[string]string) {
	t.Helper()
	dir := t.TempDir()
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	var paths []string
	for _, l := range lists {
		paths = append(paths, filepath.Join(dir, l))
	}
	var out bytes.Buffer
	code = run(paths, &out, &out)
	after = map[string]string{}
	for name := range files {
		b, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			t.Fatal(err)
		}
		after[name] = string(b)
	}
	return code, strings.ReplaceAll(out.String(), dir+string(filepath.Separator), ""), after
}

const (
	design = `module m {
  var n: int
  // The start.
  action init = n' = 0

  /// The step.
  // It ends.
  action step = all {
    n < 2, // Not more.
    n' = n + 1,
  }
  invariant small = n <= 2
  invariant low = n <= 9
}
module other {
  import m.*
  export m.*
  invariant positive = n >= 0
}
`
	list = `# The list.
models:
  - module: m
    mutants:
%s
  # The other one.
  - module: other
    breaks: positive

testdata:
  - module: m
    out: a.json
`
)

func TestConvert(t *testing.T) {
	for name, c := range map[string]struct {
		// mutants are the items in the list.
		mutants string
		// before is a part of the spec, and after what it becomes.
		before, after string
		output        string
		code          int
	}{
		"a mutant": {
			mutants: "      - name: more\n        breaks: small\n        old: n < 2\n        new: n < 3",
			before:  "    n < 2,", after: "    //goint:mutant more\n    //@breaks small\n    //@- n < 2\n    //@+ n < 3\n    n < 2,",
		},
		"it takes out": {
			mutants: "      - name: more\n        breaks: [small, low]\n        old: n < 2,\n        new: ''",
			before:  "    n < 2,", after: "    //goint:mutant more\n    //@breaks small, low\n    //@- n < 2,\n    n < 2,",
		},
		"several lines with a comment": {
			mutants: "      - name: more\n        breaks: small\n        old: |-\n          n < 2, // Not more.\n              n' = n + 1,\n        new: n' = n + 1,",
			before:  "    n < 2,", after: "    //goint:mutant more\n    //@breaks small\n    //@- n < 2,\n    //@- n' = n + 1\n    //@+ n' = n + 1\n    n < 2,",
		},
		"several lines with their own spaces": {
			mutants: "      - name: more\n        breaks: small\n        old: n' = n + 1,\n        new: |-\n          n' = if (n < 5)\n                  n + 1\n              else\n\n                n,",
			before:  "    n' = n + 1,",
			after:   "\n    //goint:mutant more\n    //@breaks small\n    //@- n' = n + 1\n    //@+ n' = if (n < 5)\n    //@+     n + 1\n    //@+ else\n    //@+   n\n    n' = n + 1,",
		},
		"comments stay next to the code": {
			mutants: "      - name: more\n        breaks: small\n        old: 'action step ='\n        new: 'action stap ='",
			before:  "  /// The step.\n", after: "  //goint:mutant more\n  //@breaks small\n  //@- action step =\n  //@+ action stap =\n\n  /// The step.\n",
		},
		"parts of words": {
			mutants: "      - name: more\n        breaks: small\n        old: 'ep = al'\n        new: 'op = al'",
			before:  "  /// The step.\n", after: "  //goint:mutant more\n  //@breaks small\n  //@- step = all\n  //@+ stop = all\n\n  /// The step.\n",
		},
		"several changes": {
			mutants: "      - name: more\n        breaks: small\n        changes:\n          - old: n < 2,\n            new: n < 4,\n          - {old: n + 1, new: n + 2}",
			code:    1, output: "the mutant \"more\" of the model m: it has several changes, and a comment makes only one",
		},
		"one stays": {
			mutants: "      - {name: more, breaks: small, old: n < 2, new: n < 3}\n      # It stays.\n      - {name: a // b, breaks: small, old: n < 2, new: n < 3}\n      - {name: gone, breaks: small, old: n < 2, new: n < 5}",
			before:  "    n < 2,",
			after:   "    //goint:mutant more\n    //@breaks small\n    //@- n < 2\n    //@+ n < 3\n\n    //goint:mutant gone\n    //@breaks small\n    //@- n < 2\n    //@+ n < 5\n    n < 2,",
			code:    1, output: "goint.yaml: 2 converted, 1 left\n  left: the mutant \"a // b\" of the model m: the name of a mutant has no // in it\n",
		},
		"no such property": {
			mutants: "      - {name: more, breaks: smal, old: n < 2, new: n < 3}",
			code:    1, output: "goint would not check it with the model m",
		},
	} {
		t.Run(name, func(t *testing.T) {
			for _, end := range []string{"\n", "\r\n"} {
				win := func(s string) string { return strings.ReplaceAll(s, "\n", end) }
				code, out, files := converted(t, map[string]string{"m.qnt": win(design), "goint.yaml": win(fmt.Sprintf(list, c.mutants))}, "goint.yaml")
				if code != c.code || !strings.Contains(out, c.output) {
					t.Errorf("code %d with\n%swant %d with\n%s", code, out, c.code, c.output)
				}
				if want := win(strings.Replace(design, c.before, c.after, 1)); files["m.qnt"] != want {
					t.Errorf("got\n%s\nwant\n%s", files["m.qnt"], want)
				}
			}
		})
	}
}

// TestModel checks that a comment names its model only if goint could take several.
func TestModel(t *testing.T) {
	const mutants = "models:\n  - module: m\n  - module: other\n    mutants:\n      - {name: a, breaks: positive, old: n + 1, new: n - 1}\n      - {name: b, breaks: small, old: n < 2, new: n < 3}\n"
	code, out, files := converted(t, map[string]string{"m.qnt": design, "goint.yaml": mutants}, "goint.yaml")
	if code != 0 || strings.Count(files["m.qnt"], "//@model") != 1 || !strings.Contains(files["m.qnt"], "//goint:mutant b\n    //@model other\n") {
		t.Errorf("code %d\n%s%s", code, out, files["m.qnt"])
	}
}

// TestSameName has a mutant twice. The second one needs no comment only if it is the same.
func TestSameName(t *testing.T) {
	const twice = "models:\n  - module: m\n    mutants:\n      - {name: a, breaks: small, old: n < 2, new: n < 3}\n      - {name: a, breaks: low, old: n < 2, new: n < 3}\n"
	code, out, files := converted(t, map[string]string{"m.qnt": design, "a.yaml": strings.Replace(twice, "- {name: a, breaks: low", "- {name: b, breaks: low", 1), "b.yaml": strings.Replace(twice, "- {name: a, breaks: small", "- {name: c, breaks: small", 1)}, "a.yaml", "b.yaml")
	if code != 1 || !strings.Contains(out, "b.yaml: 1 converted, 1 left\n  left: the mutant \"a\" of the model m: the file has another mutant \"a\"") || strings.Count(files["m.qnt"], "//goint:mutant") != 3 {
		t.Errorf("code %d\n%s%s", code, out, files["m.qnt"])
	}
}

// TestOtherStart has a mutant of a module that the same list or another one also has with another step. goint check would take the first of them for a comment.
func TestOtherStart(t *testing.T) {
	const mutant = "\n    mutants:\n      - {name: a, breaks: small, old: n < 2, new: n < 3}\n"
	const one, two = "  - module: m", "  - module: m\n    step: init"
	for _, c := range []struct {
		a, b string
		left string
	}{
		{one + "\n" + two + mutant, "", "a.yaml"},
		{one, two + mutant, "a.yaml"},
		{two + mutant, one, "b.yaml"},
		{two + mutant + one, two, ""},
		{one + "\n    temporal: t", one + mutant, ""},
		{two + "\n    breaks: small", one + mutant, ""},
	} {
		in := map[string]string{"m.qnt": strings.Replace(design, "  invariant low", "  temporal t = always(n < 9)\n  invariant low", 1), "a.yaml": "models:\n" + c.a}
		lists := []string{"a.yaml"}
		if c.b != "" {
			in["b.yaml"] = "models:\n" + c.b
			lists = append(lists, "b.yaml")
		}
		before := in["m.qnt"]
		code, out, files := converted(t, in, lists...)
		if left := code == 1 && files["m.qnt"] == before && strings.Contains(out, c.left+" has the module with another init or step"); left != (c.left != "") || !left && code != 0 {
			t.Errorf("%s\nand %s\ncode %d\n%s", c.a, c.b, code, out)
		}
	}
}

// TestOrderOfProperties has a mutant in two lists that name its properties in another order.
func TestOrderOfProperties(t *testing.T) {
	const one = "models:\n  - module: m\n    mutants:\n      - {name: a, breaks: [%s], old: n < 2, new: n < 13}\n"
	code, out, files := converted(t, map[string]string{"m.qnt": design, "a.yaml": fmt.Sprintf(one, "small, low"), "b.yaml": fmt.Sprintf(one, "low, small")}, "a.yaml", "b.yaml")
	if code != 0 || strings.Count(files["m.qnt"], "//goint:mutant") != 1 {
		t.Errorf("code %d\n%s%s", code, out, files["m.qnt"])
	}
}

// TestOtherFile checks a change of another file.
func TestOtherFile(t *testing.T) {
	code, out, files := converted(t, map[string]string{
		"a.qnt": "module a {\n  pure val N = 2\n}\n", "m.qnt": "module m {\n  import a.* from \"./a\"\n  var n: int\n  action init = n' = 0\n  action step = n' = N\n  invariant small = n < 3\n}\n",
		"goint.yaml": "models:\n  - module: m\n    mutants:\n      - {name: x, breaks: small, in: a.qnt, old: '2', new: '3'}\n",
	}, "goint.yaml")
	if code != 0 || files["a.qnt"] != "module a {\n  //goint:mutant x\n  //@breaks small\n  //@- 2\n  //@+ 3\n  pure val N = 2\n}\n" {
		t.Errorf("code %d\n%s%v", code, out, files)
	}
}

// TestForms has a spec with block comments and with different line ends, and mutants that need some care.
func TestForms(t *testing.T) {
	const spec = "module m {\n  var n: int\r\n  /* The start.\n  // Of all. */ action/* */init = n' = 0\n  action step = any {\n    all { n < 2, n < 2 and n < 3, n' = n + 1 },\r\n  }\n  invariant small = n < 3\n}\n"
	const mutants = `models:
  - module: m
    mutants:
      - {name: " a  start ", breaks: [small, small], old: "action/* */init", new: action start}
      - {name: more, breaks: small, old: "{ n < 2,", new: "{ n < 4,"}
      - {name: comma, breaks: small, old: "n < 2,", new: "n < 5,"}
`
	const want = "module m {\n  var n: int\r\n\n  //goint:mutant a start\n  //@breaks small\n  //@- action init\n  //@+ action start\n\n  /* The start.\n  // Of all. */ action/* */init = n' = 0\n" +
		"  action step = any {\n    //goint:mutant more\r\n    //@breaks small\r\n    //@- { n < 2\r\n    //@+ { n < 4\r\n\r\n    //goint:mutant comma\r\n    //@breaks small\r\n    //@- n < 2,\r\n    //@+ n < 5,\r\n" +
		"    all { n < 2, n < 2 and n < 3, n' = n + 1 },\r\n  }\n  invariant small = n < 3\n}\n"
	code, out, files := converted(t, map[string]string{"m.qnt": spec, "goint.yaml": mutants}, "goint.yaml")
	if code != 0 || files["m.qnt"] != want {
		t.Errorf("code %d\n%sgot\n%q\nwant\n%q", code, out, files["m.qnt"], want)
	}
	if files["goint.yaml"] != mutants {
		t.Errorf("the list is now\n%s", files["goint.yaml"])
	}
	// The second time, everything is there.
	files["m.qnt"] = want
	if code, out, after := converted(t, files, "goint.yaml"); code != 0 || after["m.qnt"] != want || !strings.Contains(out, "3 converted, 0 left") {
		t.Errorf("code %d\n%sgot\n%q", code, out, after["m.qnt"])
	}
}

// TestSamePlace checks that no mutant gets lost if the lists have the same specs in directories with different names.
func TestSamePlace(t *testing.T) {
	dir := t.TempDir()
	const one = "models:\n  - module: m\n    mutants:\n      - {name: %s, breaks: small, old: n < 2, new: n < %d}\n"
	for name, text := range map[string]string{"a/m.qnt": design, "a/goint.yaml": fmt.Sprintf(one, "a", 3), "b/goint.yaml": fmt.Sprintf(one, "b", 4), "a/c.yaml": fmt.Sprintf(one, "c", 5)} {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := errors.Join(os.MkdirAll(filepath.Dir(path), 0o700), os.WriteFile(path, []byte(text), 0o600)); err != nil {
			t.Fatal(err)
		}
	}
	// On Windows, not everybody can make a symbolic link.
	if err := os.Link(filepath.Join(dir, "a", "m.qnt"), filepath.Join(dir, "b", "m.qnt")); err != nil {
		t.Skip(err)
	}
	t.Chdir(dir)
	var out bytes.Buffer
	code := run([]string{"a", "b", filepath.Join(dir, "a", "c.yaml")}, &out, &out)
	b, err := os.ReadFile("a/m.qnt")
	if code != 0 || err != nil || strings.Count(string(b), "//goint:mutant") != 3 {
		t.Errorf("code %d, %v\n%s%s", code, err, &out, b)
	}
}

// TestImportsOfLink has two directories with the same file, which imports another one in each.
func TestImportsOfLink(t *testing.T) {
	dir := t.TempDir()
	const base = "module base {\n  pure val N = %d\n}\n"
	const list = "models:\n  - module: m\n    mutants:\n      - {name: more, breaks: small, in: base.qnt, old: N = %[1]d, new: N = 9}\n"
	for name, text := range map[string]string{
		"a/m.qnt":    "module m {\n  import base.* from \"./base\"\n  var n: int\n  action init = n' = 0\n  action step = all { n < N, n' = n + 1 }\n  invariant small = n < 5\n}\n",
		"a/base.qnt": fmt.Sprintf(base, 2), "b/base.qnt": fmt.Sprintf(base, 3), "a/goint.yaml": fmt.Sprintf(list, 2), "b/goint.yaml": fmt.Sprintf(list, 3),
	} {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := errors.Join(os.MkdirAll(filepath.Dir(path), 0o700), os.WriteFile(path, []byte(text), 0o600)); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Link(filepath.Join(dir, "a", "m.qnt"), filepath.Join(dir, "b", "m.qnt")); err != nil {
		t.Skip(err)
	}
	var out bytes.Buffer
	if code := run([]string{filepath.Join(dir, "a"), filepath.Join(dir, "b")}, &out, &out); code != 0 {
		t.Errorf("code %d\n%s", code, &out)
	}
}

// TestMistakesInSpecs has specs that goint check refuses. Then the program changes nothing.
func TestMistakesInSpecs(t *testing.T) {
	for other, want := range map[string]string{
		"module o {\n  //goint:mutant b\n  //@breaks small\n  //@- 3\n  pure val N = 2\n}\n": "z.qnt:2:3: [goint] the mutant \"b\": line 5 does not have the code after //@-",
		"module m {\n  pure val N = 2\n}\n":                                                  "m.qnt and z.qnt both have the module m",
		"module o {\n":                                                                       "z.qnt:2:1: [QNT000]",
	} {
		before := map[string]string{"m.qnt": design, "z.qnt": other, "goint.yaml": "models:\n  - module: m\n    mutants:\n      - {name: a, breaks: small, old: n < 2, new: n < 3}\n"}
		if code, out, after := converted(t, before, "goint.yaml"); code != 2 || !strings.Contains(out, want) || !maps.Equal(before, after) {
			t.Errorf("code %d\n%s%v, want %s", code, out, after, want)
		}
	}
}

// TestLineEnds has a string that goes over several lines, in a file of Windows. The comment keeps the string as it is.
func TestLineEnds(t *testing.T) {
	spec := strings.ReplaceAll(strings.Replace(design, "  var n", "  pure val TEXT = \"a\nb\"\n  var n", 1), "\n", "\r\n")
	code, out, files := converted(t, map[string]string{"m.qnt": spec, "goint.yaml": "models:\n  - module: m\n    mutants:\n      - {name: a, breaks: small, old: n < 2, new: n < 3}\n"}, "goint.yaml")
	if code != 0 || !strings.Contains(files["m.qnt"], "\"a\r\nb\"") || !strings.Contains(files["m.qnt"], "//goint:mutant a\r\n") {
		t.Errorf("code %d\n%s%q", code, out, files["m.qnt"])
	}
}

// TestSeveralLists checks that the comments of one list do not disturb the mutants of another one.
func TestSeveralLists(t *testing.T) {
	const one = "models:\n  - module: m\n    mutants:\n      - {name: %s, breaks: small, old: \"%s\", new: \"%s\"}\n"
	code, out, files := converted(t, map[string]string{"m.qnt": design, "a.yaml": fmt.Sprintf(one, "a", "n' = n + 1", "n' = n + 2"), "b.yaml": fmt.Sprintf(one, "b", "n < 2, // Not more.\\n    n'", "n < 3, n'")}, "a.yaml", "b.yaml")
	if code != 0 || strings.Count(files["m.qnt"], "//goint:mutant") != 2 {
		t.Errorf("code %d\n%s%v", code, out, files)
	}

	// A blank line alone makes the code of the second one unique, also after the first one has a comment.
	twice := strings.Replace(design, "    n' = n + 1,", "    n < 7,\n\n    n < 8,\n    n < 7,\n    n < 8,\n    n' = n + 1,", 1)
	code, out, files = converted(t, map[string]string{"m.qnt": twice, "a.yaml": fmt.Sprintf(one, "a", "n' = n + 1", "n' = n + 2"), "b.yaml": fmt.Sprintf(one, "b // c", "n < 7,\\n\\n    n < 8", "n < 6")}, "a.yaml", "b.yaml")
	if _, _, times := suite.Find(files["m.qnt"], "n < 7,\n\n    n < 8"); code != 1 || times != 1 || !strings.Contains(out, "a.yaml: 1 converted") {
		t.Errorf("code %d and %d times\n%s%v", code, times, out, files["m.qnt"])
	}
}

// TestReasons checks that no reason names a line, since those are of a text that the program has not written.
func TestReasons(t *testing.T) {
	const two = "models:\n  - module: m\n    mutants:\n      - {name: a, breaks: small, old: \"%s\", new: \"%s\"}\n  - module: o\n    mutants:\n      - {name: a, breaks: low, old: n < 2, new: n < 3}\n"
	more := strings.Replace(design, "    n < 2,", "    n < 2, n < 7, n < 7,", 1) + "module o {\n  import m.*\n  export m.*\n}\n"
	for _, change := range [][2]string{{"n < 2", "n < 3"}, {"n < 2, n < 7", "n < 7, n < 2"}, {"n + 1", "n + \\\"1\\n\\\""}} {
		_, out, _ := converted(t, map[string]string{"m.qnt": more, "goint.yaml": fmt.Sprintf(two, change[0], change[1])}, "goint.yaml")
		if !strings.Contains(out, "  left: ") || regexp.MustCompile(`line \d|qnt:`).MatchString(out) {
			t.Errorf("%q:\n%s", change, out)
		}
	}
}

// TestRandom converts random changes of a real spec, all in one list. Each mutant must give the same spec as before.
func TestRandom(t *testing.T) {
	b, err := os.ReadFile("../../examples/login/login.qnt")
	if err != nil {
		t.Fatal(err)
	}
	src := strings.ReplaceAll(string(b), "\r\n", "\n")
	tokens, _, err := syntax.Tokens(src)
	if err != nil {
		t.Fatal(err)
	}
	// The model does not use the last module.
	tokens = tokens[:slices.IndexFunc(tokens, func(t syntax.Token) bool { return t.Text == "login_cases" })]
	r := rand.New(rand.NewPCG(1, 2))
	yaml := "models:\n  - module: login_design\n    mutants:\n"
	want, mutants := map[string]string{}, map[string]suite.Mutant{}
	for i := range 1000 {
		first := r.IntN(len(tokens) - 20)
		at := tokens[first].Pos + r.IntN(tokens[first].End-tokens[first].Pos)
		end := at + 1 + r.IntN(60)
		old := src[at:end]
		replacement := []string{"", "x", old + " ", "(" + old + ")", strings.ToUpper(old)}[r.IntN(5)]
		mu := suite.Mutant{Changes: []suite.Change{{Old: old, New: &replacement}}}
		texts, err := mu.Apply("m.qnt", func(string) (string, error) { return src, nil })
		if err != nil {
			continue
		}
		if _, err := syntax.Parse("m.qnt", texts["m.qnt"]); err != nil {
			continue
		}
		if same, err := sameCode(src, texts["m.qnt"]); same || err != nil {
			continue
		}
		name := fmt.Sprintf("mutant %d", i)
		want[name], mutants[name] = texts["m.qnt"], mu
		yaml += fmt.Sprintf("      - {name: %s, breaks: fewGuesses, old: %s, new: %s}\n", name, strconv.Quote(old), strconv.Quote(replacement))
	}
	if len(want) < 100 {
		t.Fatalf("only %d mutants", len(want))
	}
	_, out, files := converted(t, map[string]string{"login.qnt": src, "goint.yaml": yaml}, "goint.yaml")
	f, err := syntax.Parse("login.qnt", files["login.qnt"])
	if err != nil {
		t.Fatal(err)
	}
	ms, err := mutant.Read(f)
	if err != nil {
		t.Fatal(err)
	}
	got := map[string]string{}
	for _, m := range ms {
		got[m.Name] = m.Source()
	}
	left := 0
	for _, name := range slices.Sorted(maps.Keys(want)) {
		// The list still has it, and the comments of the others can be between its lines.
		texts, err := mutants[name].Apply("m.qnt", func(string) (string, error) { return files["login.qnt"], nil })
		if err != nil {
			t.Errorf("%s in the list: %v", name, err)
		} else if same, err := sameCode(texts["m.qnt"], want[name]); !same || err != nil {
			t.Errorf("%s in the list changes something else", name)
		}
		if strings.Contains(out, fmt.Sprintf("left: the mutant %q", name)) {
			left++
			continue
		}
		if same, err := sameCode(got[name], want[name]); !same || err != nil {
			t.Errorf("%s changes something else", name)
		}
	}
	t.Logf("%d of %d are left", left, len(want))
	if left > len(want)/5 {
		t.Errorf("%d of %d are left", left, len(want))
	}
}
