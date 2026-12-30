package main

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const (
	// counter has a model with a mutant that small notices, and never does not.
	counter = `module counter {
  var n: int
  action init = n' = 0
  //goint:mutant it goes on
  %s
  //@- n < 2
  //@+ n < 3
  action step = all { n < 2, n' = n + 1 }
  action other = n' = 1
  invariant small = n <= 2
  %s
}
`
	// checker checks counter in a module of its own.
	checker = "module %s {\n  import counter.* from \"./counter\"\n  export counter.*\n  invariant positive = n >= 0\n}\n"
)

// spec returns counter with lines in the mutant and with more definitions.
func spec(lines, more string) string { return fmt.Sprintf(counter, lines, more) }

func TestMutantInComment(t *testing.T) {
	const small = "//@breaks small"
	list := func(models ...string) string {
		return "models:\n  - module: " + strings.Join(models, "\n  - module: ") + "\n"
	}
	for name, c := range map[string]struct {
		files map[string]string
		args  []string
		code  int
		// want are parts of the output.
		want []string
	}{
		"it breaks": {
			files: map[string]string{"counter.qnt": spec(small, ""), "goint.yaml": list("counter")},
			want:  []string{"[ok] counter: holds (3 states)\n", "[ok] counter: mutant \"it goes on\" breaks small (4 states)\n2 of 2 checks came out as they must\n"},
		},
		"nothing notices it": {
			files: map[string]string{"counter.qnt": spec("//@breaks low", "invariant low = n <= 3"), "goint.yaml": list("counter")},
			code:  exitNo, want: []string{"[failure] counter: mutant \"it goes on\" breaks low: nothing breaks low\n", "no variant and no mutant breaks the invariant small"},
		},
		"each property must break": {
			files: map[string]string{"counter.qnt": spec("//@breaks small, low", "invariant low = n <= 3"), "goint.yaml": list("counter")},
			code:  exitNo, want: []string{"[failure] counter: mutant \"it goes on\" breaks small, low: nothing breaks low\n"},
		},
		"a temporal property, which must hold without it": {
			files: map[string]string{"counter.qnt": spec("//@breaks small, bounded", "temporal bounded = always(n <= 2)"), "goint.yaml": list("counter")},
			want:  []string{"2 of 2 checks came out as they must\n"},
		},
		"a temporal property that is false without it": {
			files: map[string]string{"counter.qnt": spec("//@breaks small, bounded", "temporal bounded = always(n <= 1)"), "goint.yaml": list("counter")},
			code:  exitNo, want: []string{"[failure] counter: holds: a temporal property is false\n"},
		},
		"the module is only imported": {
			files: map[string]string{"counter.qnt": spec(small, ""), "a.qnt": fmt.Sprintf(checker, "a"), "goint.yaml": list("a")},
			code:  exitNo, want: []string{"[ok] a: mutant \"it goes on\" breaks small (4 states)\n"},
		},
		"an instance, and a property with a prefix": {
			files: map[string]string{
				"base.qnt": "module base {\n  const N: int\n  var n: int\n  action init = n' = 0\n  //goint:mutant one more\n  //@breaks b::small\n  //@- n <\n  //@+ n <=\n  action step = all { n < N, n' = n + 1 }\n  invariant small = n <= N\n}\n",
				"m.qnt":    "module m {\n  import base(N = 3) as b from \"./base\"\n  action init = b::init\n  action step = b::step\n  observation done = b::n == 3\n}\n", "goint.yaml": list("m")},
			want: []string{"[ok] m: mutant \"one more\" breaks b::small (5 states)\n"},
		},
		"several models": {
			files: map[string]string{"counter.qnt": spec(small, ""), "a.qnt": fmt.Sprintf(checker, "a"), "goint.yaml": list("counter", "a")},
			code:  exitNo, want: []string{"counter.qnt:4:3: nothing checks the mutant \"it goes on\": the list has several models for it, so say which one with //@model: counter, a\n"},
		},
		"one of several": {
			files: map[string]string{"counter.qnt": spec("//@model a\n"+small, ""), "a.qnt": fmt.Sprintf(checker, "a"), "goint.yaml": list("counter", "a")},
			code:  exitNo, want: []string{"[ok] a: mutant \"it goes on\" breaks small (4 states)\n"},
		},
		"only one has the property": {
			files: map[string]string{
				"counter.qnt": spec("//@breaks tiny", ""), "a.qnt": strings.Replace(fmt.Sprintf(checker, "a"), "positive = n >= 0", "tiny = n < 3", 1), "goint.yaml": list("counter", "a"),
			},
			code: exitNo, want: []string{"[ok] a: mutant \"it goes on\" breaks tiny (4 states)\n"},
		},
		"another model has a property with this name": {
			files: map[string]string{"counter.qnt": spec(small, ""), "a.qnt": strings.Replace(tiny, "module m", "module a", 1), "goint.yaml": list("a", "counter")},
			code:  exitNo, want: []string{"[ok] counter: mutant \"it goes on\" breaks small (4 states)\n"},
		},
		"another model in the same file": {
			files: map[string]string{"counter.qnt": spec(small, "") + strings.NewReplacer("module m", "module a", "  action step", "  //goint:mutant two\n  //@breaks small\n  //@- 9\n  //@+ 10\n  action step").Replace(tiny), "goint.yaml": list("a", "counter")},
			want:  []string{"[ok] a: mutant \"two\" breaks small", "[ok] counter: mutant \"it goes on\" breaks small", "4 of 4 checks came out as they must\n"},
		},
		"a change in a module that the model does not use": {
			files: map[string]string{"counter.qnt": spec(small, "") + "module a {\n  //goint:mutant two\n  //@breaks small\n  //@- 1\n  //@+ 2\n  pure val N = 1\n}\n", "goint.yaml": list("counter")},
			code:  exitNo, want: []string{"nothing checks the mutant \"two\": the list has no model that must hold and uses the module a\n"},
		},
		"no model": {
			files: map[string]string{"counter.qnt": spec("//@model a\n"+small, ""), "goint.yaml": list("counter")},
			code:  exitNo, want: []string{"nothing checks the mutant \"it goes on\": the list has no model a that must hold and uses the module counter\n"},
		},
		"no property": {
			files: map[string]string{"counter.qnt": spec("//@breaks small, smal", ""), "goint.yaml": list("counter")},
			code:  exitNo, want: []string{"nothing checks the mutant \"it goes on\": the model counter has no smal\n"},
		},
		"no property in several models": {
			files: map[string]string{"counter.qnt": spec("//@breaks smal", ""), "a.qnt": fmt.Sprintf(checker, "a"), "goint.yaml": list("counter", "a")},
			code:  exitNo, want: []string{"nothing checks the mutant \"it goes on\": no model has smal\n"},
		},
		"only a variant": {
			files: map[string]string{"counter.qnt": spec(small, ""), "goint.yaml": list("counter\n    keeps: small")},
			code:  exitNo, want: []string{"nothing checks the mutant \"it goes on\": the list has no model that must hold and uses the module counter\n"},
		},
		"only testdata": {
			files: map[string]string{"counter.qnt": spec(small, ""), "goint.yaml": "testdata:\n  - module: counter\n    out: a.json\n"},
			code:  exitNo, want: []string{"nothing checks the mutant \"it goes on\": the list has no model that must hold and uses the module counter\n"},
		},
		"the list has it, too": {
			files: map[string]string{"counter.qnt": spec(small, ""), "goint.yaml": list("counter\n    mutants:\n      - {name: it goes on, breaks: small, old: 'all { n < 2', new: 'all { n < 4'}")},
			code:  exitNo, want: []string{"counter.qnt:4:3: goint.yaml has this mutant, too. Delete it there\n"},
		},
		"the list has it, too, and both have more spaces": {
			files: map[string]string{"counter.qnt": strings.Replace(spec(small, ""), "it goes on", "it  goes \t on", 1), "goint.yaml": list("counter\n    mutants:\n      - {name: it  goes on, breaks: small, old: 'all { n < 2', new: 'all { n < 4'}")},
			code:  exitNo, want: []string{"counter.qnt:4:3: goint.yaml has this mutant, too. Delete it there\n"},
		},
		"the list has it for another model": {
			// These are two checks, and none hides the other one.
			files: map[string]string{"counter.qnt": spec("//@model a\n"+small, ""), "a.qnt": fmt.Sprintf(checker, "a"), "goint.yaml": list("counter\n    mutants:\n      - {name: it goes on, breaks: small, old: 'all { n < 2', new: 'all { n < 4'}", "a")},
			code:  exitNo, want: []string{"[ok] counter: mutant \"it goes on\" breaks small (4 states)\n", "[ok] a: mutant \"it goes on\" breaks small (4 states)\n"},
		},
		"the list has another one": {
			files: map[string]string{"counter.qnt": spec(small, ""), "goint.yaml": list("counter\n    mutants:\n      - {name: it goes far, breaks: small, old: 'all { n < 2', new: 'all { n < 4'}")},
			want:  []string{"mutant \"it goes far\"", "mutant \"it goes on\"", "3 of 3 checks came out as they must\n"},
		},
		"the list has another one of the same code": {
			files: map[string]string{"counter.qnt": spec(small, ""), "goint.yaml": list("counter\n    mutants:\n      - {name: it goes far, breaks: small, old: n < 2, new: n < 4}")},
			want:  []string{"3 of 3 checks came out as they must\n"},
		},
		"the module is there several times": {
			// The first one counts, and only that one must have the property.
			files: map[string]string{"counter.qnt": spec("//@breaks small, starts", "temporal starts = n == 0 and always(n < 3)\n  action two = n' = 2"), "goint.yaml": list("counter", "counter\n    init: two")},
			want:  []string{"[ok] counter with init and step: mutant \"it goes on\" breaks small, starts (4 states)\n", "3 of 3 checks came out as they must\n"},
		},
		"only a later one breaks it": {
			files: map[string]string{"counter.qnt": spec(small, ""), "goint.yaml": list("counter\n    step: other", "counter")},
			code:  exitNo, want: []string{"[failure] counter with init and other: mutant \"it goes on\" breaks small: nothing breaks small\n"},
		},
		"a wrong type": {
			// The new code has more lines, and the mistake is still in the one of the code.
			files: map[string]string{"counter.qnt": strings.Replace(spec(small, ""), "@+ n < 3", "@+ n <\n  //@+ true", 1), "goint.yaml": list("counter")},
			code:  exitNo, want: []string{"[failure] counter: mutant \"it goes on\" breaks small: there is no answer\n", "counter.qnt:9:"},
		},
		"a mistake in the form": {
			files: map[string]string{"counter.qnt": spec("//@break small", ""), "goint.yaml": list("counter")}, args: []string{"--run=holds"},
			code: exitNoAnswer, want: []string{"counter.qnt:5:3: [goint] goint does not know //@break."},
		},
		"a mistake in the form in a directory without a list": {
			files: map[string]string{"d/counter.qnt": spec("//@break small", ""), "m.qnt": tiny, "goint.yaml": list("m")}, args: []string{"--run=holds"},
			code: exitNoAnswer, want: []string{"counter.qnt:5:3: [goint] goint does not know //@break."},
		},
		"no list in the directory": {
			files: map[string]string{"d/counter.qnt": spec(small, ""), "a.qnt": strings.Replace(fmt.Sprintf(checker, "a"), "./", "./d/", 1), "goint.yaml": list("a")},
			code:  exitNo, want: []string{"counter.qnt:4:3: nothing checks the mutant \"it goes on\": its directory has no goint.yaml\n"},
		},
		"another directory has it": {
			files: map[string]string{
				"d/counter.qnt": spec(small, ""), "d/goint.yaml": list("counter"), "a.qnt": strings.Replace(fmt.Sprintf(checker, "a"), "./", "./d/", 1), "goint.yaml": list("a"),
			},
			code: exitNo, want: []string{"d: counter: mutant \"it goes on\" breaks small (4 states)\n", "3 of 3 checks came out as they must, but the list has 1 gap\n"},
		},
	} {
		t.Run(name, func(t *testing.T) {
			dir := tree(t, c.files)
			code, stdout, stderr := goint(t, slices.Concat([]string{"check", dir + "/..."}, c.args)...)
			if code != c.code {
				t.Errorf("exit code %d, want %d", code, c.code)
			}
			for _, w := range c.want {
				if !strings.Contains(stdout+stderr, w) {
					t.Errorf("no %q", w)
				}
			}
			if t.Failed() {
				t.Logf("%s%s", stdout, stderr)
			}
		})
	}
}

// TestSeveralLists checks that a mutant needs only one of the lists of a directory. If several have its model, the first one counts.
func TestSeveralLists(t *testing.T) {
	two := tree(t, map[string]string{"counter.qnt": spec("//@breaks small", ""), "a.yaml": "models:\n  - module: counter\n", "b.yaml": "models:\n  - module: counter\n    step: other\n"})
	for args, want := range map[[2]string]int{{"a.yaml", "b.yaml"}: 0, {"b.yaml", "a.yaml"}: exitNo} {
		if code, stdout, stderr := goint(t, "check", two+"/"+args[0], two+"/"+args[1]); code != want || strings.Count(stdout, ": mutant ") != 1 {
			t.Errorf("%v: exit code %d, want %d\n%s%s", args, code, want, stdout, stderr)
		}
	}

	dir := tree(t, map[string]string{"counter.qnt": spec("//@breaks small", ""), "a.yaml": "models:\n  - module: counter\n", "b.yaml": "models:\n  - module: counter\n    keeps: small\n"})
	for _, args := range [][]string{{"a.yaml", "b.yaml"}, {"b.yaml", "a.yaml"}} {
		code, stdout, stderr := goint(t, "check", dir+"/"+args[0], dir+"/"+args[1])
		if code != 0 || strings.Count(stdout, "mutant") != 1 {
			t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
		}
	}
	if code, stdout, stderr := goint(t, "check", dir+"/b.yaml"); code != exitNo || !strings.Contains(stdout, "nothing checks the mutant") {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}

	// It is in the second list, too, where a comment could mean several models.
	const twice = "models:\n  - module: counter\n    mutants:\n      - {name: \"it  goes on\", breaks: small, old: n < 2, new: n < 5}\n"
	dir = tree(t, map[string]string{"counter.qnt": spec("//@breaks small", ""), "a.qnt": fmt.Sprintf(checker, "a"), "a.yaml": "models:\n  - module: counter\n", "b.yaml": twice + "  - module: a\n", "c.yaml": twice})
	for _, args := range [][]string{{"a.yaml", "b.yaml"}, {"b.yaml", "a.yaml"}, {"c.yaml"}} {
		var paths []string
		for _, a := range args {
			paths = append(paths, dir+"/"+a)
		}
		if code, stdout, stderr := goint(t, append([]string{"check"}, paths...)...); code != exitNo || !strings.Contains(stdout, "has this mutant, too. Delete it there") {
			t.Errorf("%v: exit code %d\n%s%s", args, code, stdout, stderr)
		}
	}

	// The list that has something to do with the mutant says what is wrong.
	dir = tree(t, map[string]string{
		"counter.qnt": spec("//@breaks small", ""), "a.qnt": fmt.Sprintf(checker, "a"), "m.qnt": tiny,
		"a.yaml": "models:\n  - module: counter\n  - module: a\n", "b.yaml": "models:\n  - module: m\n",
	})
	for _, args := range [][]string{{"a.yaml", "b.yaml"}, {"b.yaml", "a.yaml"}} {
		if _, stdout, _ := goint(t, "check", dir+"/"+args[0], dir+"/"+args[1]); !strings.Contains(stdout, "the list has several models for it") {
			t.Errorf("%v:\n%s", args, stdout)
		}
	}
}

// TestRunOfMutant checks that --run says why nothing checks a mutant that it matches.
func TestRunOfMutant(t *testing.T) {
	dir := tree(t, map[string]string{"counter.qnt": spec("//@breaks smal", ""), "goint.yaml": "models:\n  - module: counter\n"})
	for run, code := range map[string]int{"mutant": exitNo, "goes on": exitNo, "holds": 0, "goes off": exitNoAnswer} {
		got, stdout, stderr := goint(t, "check", "--run="+run, dir)
		if got != code || strings.Contains(stdout, "the model counter has no smal") != (code == exitNo) {
			t.Errorf("--run=%s: exit code %d\n%s%s", run, got, stdout, stderr)
		}
	}
}

// TestRunWithMistake checks that --run never hides a mutant only because a spec has a mistake.
func TestRunWithMistake(t *testing.T) {
	const unknown = "nothing checks the mutant \"it goes on\": the model counter has a mistake"
	wrong := strings.Replace(spec("//@breaks small", ""), "n' = 1", "m' = 1", 1)
	for name, c := range map[string]struct {
		files map[string]string
		args  string
		want  string
	}{
		"one list":        {map[string]string{"counter.qnt": wrong, "m.qnt": tiny, "goint.yaml": "models:\n  - module: m\n  - module: counter\n"}, ".", unknown},
		"the first list":  {map[string]string{"counter.qnt": wrong, "m.qnt": tiny, "a.yaml": "models:\n  - module: counter\n", "b.yaml": "models:\n  - module: m\n"}, "a.yaml b.yaml", unknown},
		"the second list": {map[string]string{"counter.qnt": wrong, "m.qnt": tiny, "a.yaml": "models:\n  - module: counter\n", "b.yaml": "models:\n  - module: m\n"}, "b.yaml a.yaml", unknown},
		"another directory": {map[string]string{
			"b/counter.qnt": spec("//@breaks small", "") + "}", "a/m.qnt": strings.Replace(tiny, "{\n", "{\n  import counter as c from \"../b/counter\"\n", 1), "a/goint.yaml": "models:\n  - module: m\n",
		}, "./...", "counter.qnt:"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Chdir(tree(t, c.files))
			code, stdout, stderr := goint(t, append([]string{"check", "--run=mutant"}, strings.Fields(c.args)...)...)
			if code != exitNo || !strings.Contains(stdout, c.want) {
				t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
			}
		})
	}
}

// TestSyntaxErrorElsewhere checks that a mistake in an imported file of another directory does not hide the other results, also if DIR/... finds this file.
func TestSyntaxErrorElsewhere(t *testing.T) {
	dir := tree(t, map[string]string{
		"lib/lib.qnt": "module lib {\n  pure val N =\n}\n", "a/bad.qnt": "module bad {\n  import lib.* from \"../lib/lib\"\n}\n", "a/m.qnt": tiny, "a/goint.yaml": "models:\n  - module: bad\n  - module: m\n",
	})
	if code, stdout, stderr := goint(t, "check", dir+"/..."); code != exitNo || !strings.Contains(stdout, "[ok] m: holds") || !strings.Contains(stdout, "lib.qnt:3:1") {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
	// Without the import, no list has anything to do with it.
	if err := os.WriteFile(filepath.Join(dir, "a", "bad.qnt"), []byte("module bad {}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if code, stdout, stderr := goint(t, "check", dir+"/..."); code != exitNoAnswer || !strings.Contains(stderr, "lib.qnt:3:1") {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
}

// TestMistakeInMutant checks which commands look at the form of a mutant. Those that run a spec do not, so that one can try a change of a rule without its mutants.
func TestMistakeInMutant(t *testing.T) {
	const more = "run onceTest = init.then(step)\n  pure val cases = Set({ input: 1, answer: 2 })\n  var kind: int"
	dir := tree(t, map[string]string{
		"counter.qnt": strings.NewReplacer("init = n' = 0", "init = all { n' = 0, kind' = 0 }", "@- n < 2", "@- n < 4", "n' = n + 1", "n' = n + 1, kind' = 0", "other = n' = 1", "other = all { n' = 1, kind' = 0 }").
			Replace(spec("//@breaks small", more)) + "module more { pure val N = 1 }\n",
		"a.qnt": fmt.Sprintf(checker, "a"), "goint.yaml": "testdata:\n  - module: counter\n    out: a.json\n",
	})
	const mistake = "counter.qnt:4:3: [goint] the mutant \"it goes on\": line 8 does not have the code after //@-\n"
	for _, c := range []struct {
		args string
		code int
	}{
		{"typecheck counter.qnt", exitNo}, {"typecheck a.qnt", exitNo}, {"typecheck a.qnt counter.qnt", exitNo}, {"generate --root . .", exitNo}, {"check .", exitNoAnswer},
		{"verify counter.qnt", 0}, {"run counter.qnt --max-samples=1", 0}, {"test counter.qnt", 0},
	} {
		t.Run(c.args, func(t *testing.T) {
			t.Chdir(dir)
			code, stdout, stderr := goint(t, strings.Fields(c.args)...)
			want := 1
			if c.code == 0 {
				want = 0
			}
			if code != c.code || strings.Count(stdout+stderr, mistake) != want {
				t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
			}
		})
	}
}

// TestMutantsInList checks that a list with mutants still works, and that goint says once that this will end.
func TestMutantsInList(t *testing.T) {
	const old = "models:\n  - module: m\n    mutants:\n      - {name: a, breaks: small, old: n < 9, new: n < 10}\n      - {name: b, breaks: small, old: n < 9, new: n < 11}\n"
	const data = "  - module: data\ntestdata:\n  - module: data\n    out: data.json\n"
	dir := tree(t, map[string]string{
		"m.qnt":    tiny,
		"data.qnt": "module data {\n  import m.* from \"./m\"\n  export m.*\n  observation done = n == 9\n  pure val cases = Set({ input: 1, answer: 2 })\n}\n",
		"old.yaml": old + data, "new.yaml": "models:\n  - module: m\n" + data,
	})
	for _, args := range [][]string{{"check"}, {"check", "--run=holds"}, {"generate", "--root", dir}} {
		for list, want := range map[string]int{"old": 1, "new": 0} {
			_, stdout, stderr := goint(t, slices.Concat(args, []string{dir + "/" + list + ".yaml"})...)
			if strings.Count(stderr, "[warning] ") != want || strings.Contains(stdout, "[warning] ") || want == 1 && !strings.Contains(stderr, "old.yaml: goint 0.5.0 will not read mutants from a list") {
				t.Errorf("%v %s:\n%s%s", args, list, stdout, stderr)
			}
		}
	}
	if code, stdout, _ := goint(t, "check", dir+"/old.yaml"); code != 0 || strings.Count(stdout, "[ok] m: mutant") != 2 {
		t.Errorf("exit code %d\n%s", code, stdout)
	}
}
