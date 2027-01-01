package suite

import (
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
  - module: second_design
    temporal: ends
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
	gen := "./gen"
	want := []Model{
		{Module: "design", Init: "init", Step: "step"},
		{Module: "second_design", Init: "init", Step: "step", Temporal: Names{"ends"}},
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
	for _, program := range []string{
		"x", "x,\n          y", "\"x,\n          y\"", "'x,\n          y'", "\"x,\n\n          y\"", "'x,\n\n          y'", "\"x, \\\n          y\"",
		"|\n          x\n          y", "|-\n          x\n\n          y", "|+\n          x\n\n", ">\n          x\n          y", ">-\n          x\n\n          y",
	} {
		text := strings.Replace(good, "program: ./gen", "program: "+program, 1)
		want, err := parse([]byte(text))
		if err != nil {
			t.Fatalf("%s: %v", program, err)
		}
		for _, same := range []string{strings.ReplaceAll(text, "\n", "\r\n"), "\ufeff" + text, "\ufeff" + strings.ReplaceAll(text, "\n", "\r\n")} {
			if got, err := parse([]byte(same)); err != nil || !reflect.DeepEqual(got, want) {
				t.Errorf("%q: got %+v, %v, want %+v", same, got, err, want)
			}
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
	{"  - module: second_design", "    mutants: []\n  - module: second_design", "goint does not read the key mutants any more", true},
	{"  - module: second_design", "    <<: {mutants: ~}\n  - module: second_design", "goint does not read the key mutants any more", true},
	// This is what older versions have read, with a number that they refused.
	{"  - module: second_design", "    mutants: [{name: 7, breaks: safe, old: a, new: ''}]\n  - module: second_design", "goint does not read the key mutants any more", true},
	{"  - module: second_design", "    mutants:\n  - module: second_design", "goint does not read the key mutants any more", true},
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
