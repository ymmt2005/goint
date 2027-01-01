package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTemporalGaps checks which temporal properties of a list something must break, and that it does not matter which list has them, and which directory the definition.
func TestTemporalGaps(t *testing.T) {
	const design = `module design {
  var x: int
  action init = x' = 0
  action step = x' = 1 - x
  action stop = x' = x
  temporal live = always(eventually(x == 1)) or always(eventually(x == 0))
  temporal both = weakFair(step, x) implies always(eventually(x == 1)) and always(eventually(x == 0))
  temporal other = eventually(x == 1)
  temporal reach(n) = always(eventually(x == n))
}`
	const model = "module model { import design.* from \"%\" }\nmodule named { import design as D from \"%\" }\n"
	in := func(from string) string { return strings.ReplaceAll(model, "%", from) }
	const gap = "no variant and no mutant breaks the temporal property both"
	// mutated is design with a mutant that breaks a property.
	mutated := func(breaks string) string {
		return strings.Replace(design, "  action step", "  //goint:mutant m\n  //@breaks "+breaks+"\n  //@- 1 - x\n  //@+ x\n  action step", 1)
	}
	for name, c := range map[string]struct {
		files map[string]string
		args  []string
		code  int
		want  string
	}{
		"nothing breaks it": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design, temporal: both}\n"}, code: exitNo, want: gap,
		},
		"a mutant does": {
			files: map[string]string{"design.qnt": mutated("both"), "goint.yaml": "models:\n  - module: design\n    temporal: both\n"}, want: "2 of 2",
		},
		"nothing breaks one of another directory": {
			files: map[string]string{"a/design.qnt": design, "b/model.qnt": in("../a/design"), "b/goint.yaml": "models:\n  - {module: model, temporal: both}\n  - {module: named, init: 'D::init', step: 'D::step', temporal: 'D::both'}\n"},
			args:  []string{"b"}, code: exitNo, want: "1 gap",
		},
		"a list of the other directory breaks it": {
			files: map[string]string{
				"a/design.qnt": mutated("both"), "a/goint.yaml": "models:\n  - module: design\n    temporal: both\n",
				"b/model.qnt": in("../a/design"), "b/goint.yaml": "models:\n  - {module: model, temporal: both}\n  - {module: named, init: 'D::init', step: 'D::step', temporal: 'D::both'}\n",
			},
			args: []string{"./..."}, want: "4 of 4",
		},
		"two lists, and two ways to write the path of one": {
			files: map[string]string{
				"a/design.qnt": design, "b/model.qnt": in("../a/design"), "b/goint.yaml": "models:\n  - {module: model, temporal: both}\n  - {module: named, init: 'D::init', step: 'D::step', temporal: 'D::both'}\n",
				"c/other.qnt": strings.ReplaceAll(in("../a/design"), "model", "other"), "c/goint.yaml": "models:\n  - {module: other, temporal: both}\n",
			},
			args: []string{"b", "DIR/c"}, code: exitNo, want: "has 1 gap",
		},
		"two wrong names": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design, temporal: [bot, both, onec]}\n"},
			code:  exitNo, want: "[failure] design: holds: temporal has \"bot\", which is no name of a temporal definition. Define one, so that breaks can name it, too\n    temporal has \"onec\", ",
		},
		"an expression": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design, temporal: 'reach(1)'}\n"},
			code:  exitNo, want: `design: holds: temporal has "reach(1)", which is no name of a temporal definition`,
		},
		"a name with a space": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design, temporal: 'both '}\n"},
			code:  exitNo, want: `design: holds: temporal has "both ", which is no name of a temporal definition`,
		},
		"an action": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design, temporal: step}\n"},
			code:  exitNo, want: `design: holds: temporal has "step", which is no name of a temporal definition`,
		},
		"an expression that must be false": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design, step: stop, breaks: ['x > 0', other]}\n"},
			want:  "1 of 1",
		},
		"a wrong name, and a mutant that is as it must be": {
			files: map[string]string{"design.qnt": mutated("both"), "goint.yaml": "models:\n  - module: design\n    temporal: [bot, both]\n"}, code: exitNo, want: "1 of 2 checks",
		},
		"it is false without the mutant, too": {
			files: map[string]string{"design.qnt": mutated("other"), "goint.yaml": "models:\n  - module: design\n"},
			code:  exitNo, want: "[failure] design: holds: a temporal property is false",
		},
		"nothing breaks one that a variant keeps": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design, step: stop, breaks: other, keeps: live}\n"},
			code:  exitNo, want: "no variant and no mutant breaks the temporal property live\n2 of 2 checks came out as they must, but the list has 1 gap",
		},
		"nothing to check": {
			files: map[string]string{"design.qnt": design, "goint.yaml": "models:\n  - {module: design}\n"}, code: exitNo, want: "and the list names no temporal property",
		},
	} {
		t.Run(name, func(t *testing.T) {
			dir := tree(t, c.files)
			t.Chdir(dir)
			args := c.args
			if args == nil {
				args = []string{"goint.yaml"}
			}
			for i, a := range args {
				args[i] = filepath.FromSlash(strings.Replace(a, "DIR", dir, 1))
			}
			code, stdout, stderr := goint(t, append([]string{"check"}, args...)...)
			if out := stdout + stderr; code != c.code || !strings.Contains(out, c.want) {
				t.Errorf("exit code %d, want %d and %q:\n%s", code, c.code, c.want, out)
			}
		})
	}
}
