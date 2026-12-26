package suite

import (
	"errors"
	"maps"
	"reflect"
	"strings"
	"testing"
)

const good = `
models:
  - module: design
    mutants:
      - name: two changes
        breaks: [safe, live]
        changes:
          - old: a b
            new: c
          - in: other.qnt
            old: |-
              d
                e
            new: ''
          - old: f
            new: h
      - name: one change
        breaks: safe
        in: other.qnt
        old: f
        new: g
  - module: second_design
    mutants:
      - name: one change
        breaks: live
        old: x
        new: y
  - module: variant
    breaks: safe
    keeps: [live]
  - module: variant
    init: start
    step: another
    keeps: live
testdata:
  - module: cases
    out: cases.json
`

func TestParse(t *testing.T) {
	c, empty, g, h, y := "c", "", "g", "h", "y"
	want := []Model{
		{Module: "design", Init: "init", Step: "step", Mutants: []Mutant{
			{Name: "two changes", Breaks: Names{"safe", "live"}, Changes: []Change{{"", "a b", &c}, {"other.qnt", "d\n  e", &empty}, {"", "f", &h}}},
			{Name: "one change", Breaks: Names{"safe"}, Changes: []Change{{"other.qnt", "f", &g}}},
		}},
		{Module: "second_design", Init: "init", Step: "step", Mutants: []Mutant{{Name: "one change", Breaks: Names{"live"}, Changes: []Change{{"", "x", &y}}}}},
		{Module: "variant", Init: "init", Step: "step", Breaks: Names{"safe"}, Keeps: Names{"live"}},
		{Module: "variant", Init: "start", Step: "another", Keeps: Names{"live"}},
	}
	got, err := parse([]byte(good))
	if err != nil || !reflect.DeepEqual(got.Models, want) || got.Testdata == nil {
		t.Fatalf("got %+v, %v", got, err)
	}
}

// TestParseWindows checks that the line ends of Windows change nothing, in any kind of text, and neither does the mark that
// some of its programs put before the text.
func TestParseWindows(t *testing.T) {
	for _, old := range []string{
		"x", "x,\n          y", "\"x,\n          y\"", "'x,\n          y'", "\"x,\n\n          y\"", "'x,\n\n          y'", "\"x, \\\n          y\"",
		"|\n          x\n          y", "|-\n          x\n\n          y", "|+\n          x\n\n", ">\n          x\n          y", ">-\n          x\n\n          y",
	} {
		text := strings.Replace(good, "old: x", "old: "+old, 1)
		want, err := parse([]byte(text))
		if err != nil {
			t.Fatalf("%s: %v", old, err)
		}
		for _, same := range []string{strings.ReplaceAll(text, "\n", "\r\n"), "\ufeff" + text, "\ufeff" + strings.ReplaceAll(text, "\n", "\r\n")} {
			if got, err := parse([]byte(same)); err != nil || !reflect.DeepEqual(got, want) {
				t.Errorf("%q: got %+v, %v, want %+v", same, got, err, want)
			}
		}
	}
}

// TestComments checks that a mutant makes no new comment, since that could hide what its writer does not see.
func TestComments(t *testing.T) {
	const file = "a,\nb, 30, // d\ne \"//\" f\n/* g */ h\n// i\nj\n"
	const wrong = "the change makes a new comment in main.qnt, "
	after := func(old, new string) string { return strings.Replace(file, old, new, 1) }
	for text, want := range map[string]string{
		"old: a,\nnew: x, // why":                                        wrong + `"// why"`,
		"old: a,\nnew: x, /* why */":                                     wrong + `"/* why */"`,
		"old: a,\nnew: x, /// why":                                       wrong,
		"old: b,\nnew: x, // why":                                        wrong + `"// why 30, // d"`,
		"old: b, 30,\nnew: // b, 30,":                                    wrong,
		"old: b,\nnew: x /*":                                             wrong,
		"old: a,\nnew: x, // why\n  y,":                                  wrong + `"// why y,"`,
		"old: a,\nnew: |-\n  x, // why\n  y,":                            wrong + `"// why"`,
		"old: a,\nnew: \"x, /\\\n  / why\"":                              wrong,
		"old: |-\n  \" f\nnew: x\" f // why\n  y":                        wrong,
		"old: |-\n  // d\n  e\nnew: // d e":                              wrong + `"// d e`,
		"changes: [{old: 'a,', new: /}, {old: 'b,', new: '/ b,'}]":       after("a,\nb,", "/\n/ b,"),
		"changes: [{old: 'b,', new: /}, {old: ' 30,', new: '/ y'}]":      wrong,
		"changes: [{old: 'b,', new: 'x /*'}, {old: '30,', new: 'y */'}]": wrong + `"/* y */"`,
		// The file has a comment with the same text.
		"old: a,\nnew: // i": wrong + `"// i"`,
		"changes: [{old: 'b,', new: '/*'}, {old: '30,', new: 'g */'}]": wrong,
		"old: a,\nnew: /* g */": wrong + `"/* g */"`,
		// These add none.
		"old: 30,\nnew: ''":                                 after("30,", ""),
		"old: b,\nnew: '\"//\",'":                           after("b,", "\"//\","),
		"old: a,\nnew: |-\n  x,\n  y,":                      after("a,", "x,\ny,"),
		"old: 30, // d\nnew: ''":                            after("30, // d", ""),
		"old: |-\n  30, // d\n  e\nnew: |-\n  4, // d\n  x": after("30, // d\ne", "4, // d\nx"),
		"old: |-\n  g */ h\nnew: |-\n  g */ x":              after("h\n", "x\n"),
		"old: |-\n  i\n  j\nnew: |-\n  i\n  x":              after("j\n", "x\n"),
		"old: b, 3\nnew: b, 1":                              after("b, 3", "b, 1"),
	} {
		list := "models:\n  - module: a\n    mutants:\n      - name: m\n        breaks: b\n        " + strings.ReplaceAll(text, "\n", "\n        ") + "\n"
		got := ""
		s, err := parse([]byte(list))
		if err == nil {
			var files map[string]string
			files, err = s.Models[0].Mutants[0].Apply("main.qnt", func(string) (string, error) { return file, nil })
			got = files["main.qnt"]
		}
		if strings.HasPrefix(want, wrong) && (err == nil || !strings.Contains(err.Error(), want)) ||
			!strings.HasPrefix(want, wrong) && (err != nil || got != want) {
			t.Errorf("%s\ngot %q, %v, want %q", list, got, err, want)
		}
	}
}

func TestApply(t *testing.T) {
	s, err := parse([]byte(good))
	if err != nil {
		t.Fatal(err)
	}
	apply := func(i int, files map[string]string) (map[string]string, error) {
		return s.Models[0].Mutants[i].Apply("main.qnt", func(name string) (string, error) {
			if text, ok := files[name]; ok {
				return text, nil
			}
			return "", errors.New("no file " + name)
		})
	}
	got, err := apply(0, map[string]string{"main.qnt": "x a b f", "other.qnt": "d\n  e f"})
	if want := map[string]string{"main.qnt": "x c h", "other.qnt": " f"}; err != nil || !maps.Equal(got, want) {
		t.Errorf("got %q, %v", got, err)
	}
	got, err = apply(0, map[string]string{"main.qnt": "x a b f\r\n", "other.qnt": "d\r\n  e f"})
	if want := map[string]string{"main.qnt": "x c h\n", "other.qnt": " f"}; err != nil || !maps.Equal(got, want) {
		t.Errorf("with the line ends of Windows: got %q, %v", got, err)
	}
	got, err = apply(1, map[string]string{"main.qnt": "x a b f", "other.qnt": "d\n  e f"})
	if want := map[string]string{"other.qnt": "d\n  e g"}; err != nil || !maps.Equal(got, want) {
		t.Errorf("got %q, %v", got, err)
	}
	for want, files := range map[string]map[string]string{
		`"a b" occurs 0 times in main.qnt`:     {"main.qnt": "x f", "other.qnt": "d\n  e"},
		`"a b" occurs 2 times in main.qnt`:     {"main.qnt": "a b a b f", "other.qnt": "d\n  e"},
		`"d\n  e" occurs 0 times in other.qnt`: {"main.qnt": "a b f", "other.qnt": "d e"},
		"no file other.qnt":                    {"main.qnt": "a b"},
	} {
		if _, err := apply(0, files); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%q: got %v, want %q", files, err, want)
		}
	}
}

// mistakes are wrong files: good with another text in place of a part of it.
var mistakes = []struct {
	old, new, want string
	// schema is false for what the schema cannot find.
	schema bool
}{
	{good, "", "there are no models", true},
	{good, "models:\n", "there are no models", true},
	{"testdata:\n  - module: cases\n    out: cases.json", "testdata: cases", "sequence", true},
	{"  - module: cases\n    out: cases.json", "  - cases", "map", true},
	{good, "models: []\n", "there are no models", true},
	{"module: variant\n    breaks", "breaks", "models[2] has no module", true},
	{"name: two changes\n        breaks", "breaks", "the model design: mutants[0] has no name", true},
	{"[safe, live]", "[safe, ~]", "models[0].mutants[0].breaks[1] has no value", true},
	{good, "testdata: []\n", "there are no models", true},
	{good, good + "---\n" + good, "second document", false},
	{"keeps:", "keep:", `unknown field "keep"`, true},
	{"keeps: [live]", "keeps: {live: 1}", "sequence is expected", true},
	{"keeps:", "breaks:", "already defined", false},
	{"breaks: safe\n    keeps", "breaks: ''\n    keeps", "the model variant: breaks or keeps has no name in it", true},
	{"keeps: [live]", "keeps: ['']", "the model variant: breaks or keeps has no name in it", true},
	{"keeps: [live]", "keeps: []", "the model variant: breaks or keeps has no name in it", true},
	{"keeps: [live]", "keeps:", "models[2].keeps has no value", true},
	{"module: second_design", "module: design", "the model design is there twice with the same init and step", false},
	{"module: variant", "module:", "models[2].module has no value", true},
	{"    mutants:", "    breaks: [safe]\n    mutants:", "the model design has mutants, but also breaks", true},
	{"    mutants:", "    keeps: safe\n    mutants:", "the model design has mutants, but also breaks", true},
	{"name: two changes", "name:", "models[0].mutants[0].name has no value", true},
	{"name: one change", "name: two changes", `the mutant "two changes" is there twice`, false},
	{"breaks: [safe, live]", "breaks: []", `the mutant "two changes" has to name what it breaks`, true},
	{"        breaks: safe\n", "", `the mutant "one change" has to name what it breaks`, true},
	{"old: a b", "old:", "models[0].mutants[0].changes[0].old has no value", true},
	{"new: ''", "new:", "models[0].mutants[0].changes[1].new has no value. '' is an empty text", true},
	{"            new: c\n", "", "changes[0] needs old and new", true},
	{"new: c", "new: 0x10", "models[0].mutants[0].changes[0].new is no text", true},
	{"        new: g", "        new: true", "models[0].mutants[1].new is no text", true},
	{"breaks: [safe, live]", "breaks: [safe, 1.0]", "models[0].mutants[0].breaks[1] is no text", true},
	{"name: one change", "name: 7", "models[0].mutants[1].name is no text", true},
	{"new: c", "new: a b", "changes[0] changes nothing", false},
	{"        new: g\n", "", `the mutant "one change" needs old and new`, true},
	{"        old: f\n        new: g\n", "", `the mutant "one change" needs old and new`, true},
	{"        in: other.qnt\n        old: f\n        new: g\n", "", `the mutant "one change" has no old and new text`, true},
	{"        changes:", "        old: a\n        new: b\n        changes:", `the mutant "two changes" has changes, and also a change of its own`, true},
	{"          - in: other.qnt", "          - in: ../other.qnt", `"../other.qnt" is no .qnt file in this directory`, true},
	{"          - in: other.qnt", "          - in: other.txt", `"other.txt" is no .qnt file in this directory`, true},
}

// TestMistakes checks that no part of a wrong file is ignored, since a check would then be missing.
func TestMistakes(t *testing.T) {
	for _, c := range mistakes {
		text := strings.Replace(good, c.old, c.new, 1)
		if text == good {
			t.Fatalf("%q is not in the file", c.old)
		}
		if _, err := parse([]byte(text)); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%q instead of %q: got %v, want %q", c.new, c.old, err, c.want)
		}
	}
}
