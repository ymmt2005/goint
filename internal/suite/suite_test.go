package suite

import (
	"errors"
	"maps"
	"reflect"
	"strconv"
	"strings"
	"testing"
)

const (
	// good has two parts, and each of them is right alone.
	goodModels = `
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
    temporal: ends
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
`
	goodData = `testdata:
  - module: cases
    out: cases.json
  - module: runs
    histories: true
    maxSteps: 7
    out: a.b/c..d/..runs.json
    program: ./gen
`
	good = goodModels + goodData
)

func TestParse(t *testing.T) {
	c, empty, g, h, y, gen := "c", "", "g", "h", "y", "./gen"
	want := []Model{
		{Module: "design", Init: "init", Step: "step", Mutants: []Mutant{
			{Name: "two changes", Breaks: Names{"safe", "live"}, Changes: []Change{{"", "a b", &c}, {"other.qnt", "d\n  e", &empty}, {"", "f", &h}}},
			{Name: "one change", Breaks: Names{"safe"}, Changes: []Change{{"other.qnt", "f", &g}}},
		}},
		{Module: "second_design", Init: "init", Step: "step", Temporal: Names{"ends"}, Mutants: []Mutant{{Name: "one change", Breaks: Names{"live"}, Changes: []Change{{"", "x", &y}}}}},
		{Module: "variant", Init: "init", Step: "step", Breaks: Names{"safe"}, Keeps: Names{"live"}},
		{Module: "variant", Init: "start", Step: "another", Keeps: Names{"live"}},
	}
	data := []Data{{Module: "cases", Out: "cases.json"}, {Module: "runs", Histories: true, MaxSteps: 7, Out: "a.b/c..d/..runs.json", Program: &gen}}
	got, err := parse([]byte(good))
	if err != nil || !reflect.DeepEqual(got.Models, want) || !reflect.DeepEqual(got.Testdata, data) {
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

// TestFind checks that a mutant in a comment does not hide the code that a mutant in the list changes.
func TestFind(t *testing.T) {
	for _, c := range []struct {
		spec, text      string
		from, to, times int
	}{
		{"a b a", "a", 0, 1, 2},
		{"//goint:mutant a\n//@breaks a\n//@- a\n//@+ a a\na", "a", 45, 46, 1},
		{"  //@- a <\n  a < b", "a <", 13, 16, 1},
		{"// a\na", "a", 3, 4, 2},
		{"a //@- b", "b", 0, 0, 0},
		{"a,\n\n  //goint:mutant a\n  //@- b\n  b\n", "a,\n  b", 0, 35, 1},
		{"a,\n\n  //goint:mutant a\n  //@- b\n  b\n", "a,\n\n  b\n", 0, 36, 1},
		{"a,\n\n  //@- b\n\n  b\n", "a,\n\n\n\n  b", 0, 17, 1},
		{"a,\n//@- b\nb\n", "a,\n\n", 0, 3, 1},
		// Elsewhere, the blank lines must be the same.
		{"a,\n\n  b\n//@- c\n", "a,\n  b", 0, 0, 0},
		{"a,\n\n  b\na,\n  b\n//@- c\n", "a,\n  b", 8, 14, 1},
		{"a,\n\n  b\na,\n  b\n//@- c\n", "a,\n\n  b", 0, 7, 1},
		{"a,\n\n  b\n", "a,\n  b", 0, 0, 0},
		{"\"é\",\n//@- c\nb", "\"é\",\nb", 0, 14, 1},
		{"aaa", "aa", 0, 2, 1},
		{"\"//@- a\"", "a", 6, 7, 1},
		// Other comments with //@ stay.
		{"x, //@param\ny\n//@- c\n", ", \ny", 0, 0, 0},
		{"x, //@param\ny\n//@- c\n", ", //@param\ny", 1, 13, 1},
		{"//@breaksAll x\nx", "x", 13, 14, 2},
		{"//@- c\n\"a\nb\", \"a\n\nb\"", "\"a\nb\"", 7, 12, 1},
		{"", "a", 0, 0, 0},
	} {
		if from, to, times := Find(c.spec, c.text); from != c.from || to != c.to || times != c.times {
			t.Errorf("%q in %q: got %d times and %d to %d, want %d times and %d to %d", c.text, c.spec, times, from, to, c.times, c.from, c.to)
		}
	}
}

// mistakes are wrong files: good with another text in place of a part of it.
var mistakes = []struct {
	old, new, want string
	// schema is false for what the schema cannot find.
	schema bool
}{
	{good, "", "there are no models and no testdata", true},
	{good, "models:\n", "models has no value", true},
	{good, "testdata: ~\n", "testdata has no value", true},
	{goodData, "testdata:\n", "testdata has no value", true},
	{goodModels, "models:\n", "models has no value", true},
	{goodData, "testdata: []\n", "there is no testdata", true},
	{goodModels, "models: []\n", "there are no models", true},
	{"  - module: cases\n    out: cases.json", "  -", "testdata[0] has no value", true},
	{goodData, "testdata: cases\n", "sequence", true},
	{"  - module: cases\n    out: cases.json", "  - cases", "map", true},
	{"  - module: cases\n    out", "  - out", "testdata[0] has no module", true},
	{"module: cases", "module: ''", "testdata[0] has no module", true},
	{"module: cases", "module:", "testdata[0].module has no value", true},
	{"\n    out: cases.json", "", "the testdata of cases has no out", true},
	{"out: cases.json", "out: ''", "the testdata of cases has no out", true},
	{"out: cases.json", "out: 7", "testdata[0].out is no text", true},
	{"out: cases.json", "out: a.b/c..d/..runs.json", "the testdata of runs: another one writes a.b/c..d/..runs.json, too", false},
	{"out: cases.json", "out: A.b/c..d/..RUNS.json", "the testdata of runs: another one writes a.b/c..d/..runs.json, too", false},
	{"out: cases.json", "out: .json", `".json" is no path of a .json file`, true},
	{"out: cases.json", "out: a/.json", `"a/.json" is no path of a .json file`, true},
	{"out: cases.json", "out: cases.JSON", `"cases.JSON" is no path of a .json file`, true},
	{"out: cases.json", "out: ' '", `" " is no path of a .json file`, true},
	{"maxSteps: 7", "maxSteps: 0", "testdata[1].maxSteps must be a whole number greater than 0", true},
	{"maxSteps: 7", "maxSteps: many", "cannot unmarshal", true},
	{"maxSteps: 7", "maxSteps: '7'", "maxSteps", true},
	{"maxSteps: 7", "maxSteps: 7.5", "maxSteps", true},
	{"maxSteps: 7", "maxSteps: -7", "testdata[1].maxSteps must be a whole number", true},
	{"maxSteps: 7", "maxSteps:", "testdata[1].maxSteps must be a whole number", true},
	{"    out: cases.json", "    maxSteps: 7\n    out: cases.json", "the testdata of cases has maxSteps, which is only for histories", false},
	{"maxSteps: 7", "maxStates: 0", "testdata[1].maxStates must be a whole number greater than 0", true},
	{"    out: cases.json", "    maxStates: 7\n    out: cases.json", "the testdata of cases has maxStates, which is only for histories", false},
	{"histories: true", "histories: 'true'", "cannot unmarshal string", true},
	{"histories: true", "histories:", "testdata[1].histories must be true or false", true},
	{"histories: true", "history: true", `unknown field "history"`, true},
	{"out: cases.json", "out: cases.go", `"cases.go" is no path of a .json file`, true},
	{"out: cases.json", "out: /cases.json", `"/cases.json" is no path of a .json file`, true},
	{"out: cases.json", "out: ../cases.json", `"../cases.json" is no path of a .json file`, true},
	{"out: cases.json", "out: a/../cases.json", `"a/../cases.json" is no path of a .json file`, true},
	{"out: cases.json", "out: ./cases.json", `"./cases.json" is no path of a .json file`, true},
	{"out: cases.json", "out: a//cases.json", `"a//cases.json" is no path of a .json file`, true},
	{good, "models: []\n", "there are no models", true},
	{"module: variant\n    breaks", "breaks", "models[2] has no module", true},
	{"name: two changes\n        breaks", "breaks", "the model design: mutants[0] has no name", true},
	{"[safe, live]", "[safe, ~]", "models[0].mutants[0].breaks[1] has no value", true},
	{good, "testdata: []\n", "there is no testdata", true},
	{good, good + "---\n" + good, "second document", false},
	{"keeps:", "keep:", `unknown field "keep"`, true},
	{"keeps: [live]", "keeps: {live: 1}", "sequence is expected", true},
	{"keeps:", "breaks:", "already defined", false},
	{"breaks: safe\n    keeps", "breaks: ''\n    keeps", "the model variant: breaks, keeps or temporal has no name in it", true},
	{"keeps: [live]", "keeps: ['']", "the model variant: breaks, keeps or temporal has no name in it", true},
	{"keeps: [live]", "keeps: []", "the model variant: breaks, keeps or temporal has no name in it", true},
	{"keeps: [live]", "keeps:", "models[2].keeps has no value", true},
	{"temporal: ends", "temporal: []", "the model second_design: breaks, keeps or temporal has no name in it", true},
	{"temporal: ends", "temporal: ['']", "the model second_design: breaks, keeps or temporal has no name in it", true},
	{"temporal: ends", "temporal: true", "models[1].temporal is no text", true},
	{"keeps: [live]", "temporal: live", "the model variant has temporal, but also breaks or keeps", true},
	{"breaks: safe\n    keeps", "temporal: safe\n    keeps", "the model variant has temporal, but also breaks or keeps", true},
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

// TestParts checks that a file can have only one of the two kinds of entries.
func TestParts(t *testing.T) {
	for text, want := range map[string][2]int{goodModels: {4, 0}, goodData: {0, 2}, good: {4, 2}} {
		s, err := parse([]byte(text))
		if err != nil || len(s.Models) != want[0] || len(s.Testdata) != want[1] {
			t.Errorf("got %+v, %v, want %v for\n%s", s, err, want, text)
		}
	}
}

// TestNames checks the names of files that each system can have, for the reader and the schema.
func TestNames(t *testing.T) {
	root := readSchema(t)
	pattern := root["$defs"].(object)["data"].(object)["properties"].(object)["out"].(object)
	var wrong, right []string
	for c := rune(0); c < 0x180; c++ {
		name := string(c)
		names := []string{"a" + name + ".json", "a" + name + "b.json", "a" + name + "b/x.json", name + "b/x.json"}
		switch {
		case c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || strings.ContainsRune("._-", c):
			right = append(right, names...)
		case c != '/':
			wrong = append(wrong, names...)
		}
	}
	for _, device := range []string{"con", "PRN", "Aux", "nul", "com1", "COM9", "lpt1", "LPT9"} {
		wrong = append(wrong, device+".json", device+"/x.json", "a/"+device+"/x.json", "a/"+device+".tar.json", device+".d/x.json")
		right = append(right, device+"x.json", "x"+device+".json", device+"-1/x.json")
	}
	wrong = append(wrong, "a./x.json", "a/b./x.json", "./x.json", "../x.json", "a/../x.json", "/x.json", "a//x.json", "/a/x.json", ".json", "a/.json", "x.JSON", "x", "", "x.json/", "x.json\n")
	right = append(right, "x.json", ".x.json", "a.b/c..d/..x.json", "com0.json", "com10.json", "console.json", "a.json/x.json", "a..json")
	for want, names := range map[bool][]string{true: right, false: wrong} {
		for _, name := range names {
			_, err := parse([]byte("testdata:\n  - module: m\n    out: " + strconv.Quote(name) + "\n"))
			if (err == nil) != want {
				t.Errorf("%q: got %v, want it to be right: %v", name, err, want)
			}
			if got := matches(root, pattern, name); got != want {
				t.Errorf("%q: the schema says %v, want %v", name, got, want)
			}
		}
	}
}
