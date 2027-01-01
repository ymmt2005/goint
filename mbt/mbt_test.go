package mbt

import (
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/paths"
)

// recorder is a test that must fail.
type recorder struct {
	testing.TB
	text, log string
	logs      []string
	failed    bool
}

func (r *recorder) Helper() {}

func (r *recorder) Failed() bool { return r.failed }

func (r *recorder) Logf(format string, args ...any) {
	r.log = fmt.Sprintf(format, args...)
	r.logs = append(r.logs, r.log)
}

func (r *recorder) Fatalf(format string, args ...any) {
	r.text = fmt.Sprintf(format, args...)
	panic(r)
}

// failure returns how a test ends, or nothing if it goes on.
func failure(t *testing.T, f func(testing.TB)) string {
	t.Helper()
	r := &recorder{TB: t}
	func() {
		defer func() {
			if e := recover(); e != nil && e != any(r) {
				panic(e)
			}
		}()
		f(r)
	}()
	return r.text
}

// TestVersion1 reads files that must be right for ever. Never change them, since other programs have such files. A new version of the format needs files of its own.
func TestVersion1(t *testing.T) {
	type tuple struct {
		N int
		S string
	}
	type one struct {
		Bool    bool            `json:"bool"`
		Int     int             `json:"int"`
		Large   big.Int         `json:"large"`
		Str     string          `json:"str"`
		Set     []int           `json:"set"`
		Tuple   [2]any          `json:"tuple"`
		None    Variant         `json:"none"`
		Some    Variant         `json:"some"`
		Record  Variant         `json:"record"`
		Names   map[string]int  `json:"names"`
		Numbers map[int]bool    `json:"numbers"`
		States  map[Variant]int `json:"states"`
	}
	got := Cases[[]one](t, File("testdata/v1_cases.json"))
	large, _ := new(big.Int).SetString("1180591620717411303424", 10)
	want := []one{
		{true, -7, *large, `a \ / <&>`, []int{-1, 2, 10}, [2]any{1.0, "x"}, "Idle", "Holds([1,2])", `Both({"a":"x","b":1})`,
			map[string]int{"k": 1}, map[int]bool{-1: true, 2: false}, map[Variant]int{"Idle": 3}},
		{Tuple: [2]any{0.0, ""}, Set: []int{}, None: "Idle", Some: "Idle", Record: "Idle", Names: map[string]int{}, Numbers: map[int]bool{}, States: map[Variant]int{}},
	}
	if fmt.Sprintf("%+v", got) != fmt.Sprintf("%+v", want) {
		t.Errorf("got %+v, want %+v", got, want)
	}

	type state struct {
		Did string  `json:"did"`
		N   int     `json:"n"`
		Who Variant `json:"who"`
	}
	var states [][]state
	for _, h := range Histories[state](t, File("testdata/v1_histories.json")) {
		states = append(states, h.States)
	}
	if want := [][]state{
		{{"init", 0, "Nobody"}, {"add", 1, "Nobody"}, {"take", 1, `Holds(["ann",2])`}, {"take", 1, `Holds(["ann",2])`}},
		{{"init", 0, "Nobody"}, {"wait", 0, "Nobody"}},
	}; !reflect.DeepEqual(states, want) {
		t.Errorf("got %+v, want %+v", states, want)
	}
}

// TestVariableStep has a file of goint 0.3, in which a variable can have the name step.
func TestVariableStep(t *testing.T) {
	type state struct {
		Did  string `json:"did"`
		Step int    `json:"step"`
	}
	h := Histories[state](t, source(`{"version": 1, "histories": [[{"did": "init", "step": 0}, {"did": "go", "step": 1}]]}`))[0]
	if want := []state{{"init", 0}, {"go", 1}}; !reflect.DeepEqual(h.States, want) || h.Steps != nil {
		t.Errorf("got %v and the steps %v", h.States, h.Steps)
	}
}

func TestVariant(t *testing.T) {
	type both struct {
		A string `json:"a"`
		B int    `json:"b"`
	}
	v := Variant(`Both({"a":"x) (","b":1})`)
	var got both
	if err := v.Decode(&got); err != nil || v.Name() != "Both" || got != (both{"x) (", 1}) {
		t.Errorf("got %s, %+v, %v", v.Name(), got, err)
	}
	var small struct {
		A string `json:"a"`
	}
	if err := v.Decode(&small); err == nil {
		t.Errorf("the field b is lost: %+v", small)
	}
	large := struct {
		both
		C int `json:"c"`
	}{C: 7}
	if err := v.Decode(&large); err == nil {
		t.Errorf("the field c got nothing: %+v", large)
	}
	var text string
	var list []int
	if err := errors.Join(Variant(`A("x")`).Decode(&text), Variant(`B([1,2])`).Decode(&list)); err != nil || text != "x" || len(list) != 2 {
		t.Errorf("got %q, %v, %v", text, list, err)
	}
	if err := Variant("Idle").Decode(&got); err == nil || Variant("Idle").Name() != "Idle" {
		t.Errorf("Idle has a value: %v", err)
	}
	for _, text := range []string{`1`, `[]`, `{}`, `{"A": 1, "B": 2}`, `null`} {
		if err := v.UnmarshalJSON([]byte(text)); err == nil {
			t.Errorf("%s became %s", text, v)
		}
	}
}

// decodesItself has no fields that the package can know.
type decodesItself struct{ N int }

func (d *decodesItself) UnmarshalJSON(b []byte) error { d.N = len(b); return nil }

type decodesFrom struct{ N int }

func (d *decodesFrom) UnmarshalJSONFrom(dec *jsontext.Decoder) error { d.N = 1; return dec.SkipValue() }

type embedded struct {
	Who Variant `json:"who"`
}

// Embedded is exported, since the JSON package cannot set another embedded pointer.
type Embedded struct {
	Who Variant `json:"who"`
}

type rec struct {
	A int `json:"a"`
}

// source has a text in place of a file.
type source string

func (source) name() string                            { return "text" }
func (s source) read(testing.TB, bool) ([]byte, error) { return []byte(s), nil }

// TestMistakes checks that no difference between the data and the types stays unseen.
func TestMistakes(t *testing.T) {
	const histories = File("testdata/v1_histories.json")
	cases := func(text string) source { return source(`{"version": 1, "cases": ` + text + `}`) }
	type did struct {
		Did string `json:"did"`
		N   int    `json:"n"`
	}
	for _, c := range []struct {
		name string
		f    func(testing.TB)
		want string
	}{
		{"all variables", func(t testing.TB) {
			Histories[struct {
				did
				embedded
			}](t, histories)
		}, ""},
		{"a pointer", func(t testing.TB) {
			Histories[struct {
				did
				*Embedded
			}](t, histories)
		}, ""},
		{"a map", func(t testing.TB) { Histories[map[string]any](t, histories) }, ""},
		{"decodes itself", func(t testing.TB) { Histories[decodesItself](t, histories) }, ""},
		{"a new variable", func(t testing.TB) { Histories[did](t, histories) }, `testdata/v1_histories.json: history 0, state 0: `},
		{"a field that may be without a value", func(t testing.TB) {
			Histories[struct {
				did
				embedded
				Old int `json:"old,omitzero"`
			}](t, histories)
		}, ""},
		{"a field without a tag", func(t testing.TB) {
			Histories[struct {
				did
				embedded
				Old int
			}](t, histories)
		}, "history 0, state 0: the type has a field for /Old, and"},
		{"ignored and private fields", func(t testing.TB) {
			Histories[struct {
				did
				embedded
				Old   int `json:"-"`
				mine_ int
			}](t, histories)
		}, ""},
		{"another type", func(t testing.TB) { Histories[struct{ Did int }](t, histories) }, "history 0, state 0"},
		{"cases of histories", func(t testing.TB) { Cases[any](t, histories) }, "it has histories and no cases"},
		{"histories of cases", func(t testing.TB) { Histories[any](t, File("testdata/v1_cases.json")) }, "it has cases and no histories"},
		{"no file", func(t testing.TB) { Cases[any](t, File("testdata/none.json")) }, "testdata/none.json"},
		{"an old file", func(t testing.TB) { Cases[any](t, source(`[{"a": 1}]`)) }, "this is no file of goint generate"},
		{"no version", func(t testing.TB) { Cases[any](t, source(`{"cases": [1]}`)) }, "since it has no version"},
		{"another form of missing", func(t testing.TB) {
			Histories[any](t, source(`{"version": 1, "missing": 1, "histories": [[{"n": 0}, {"n": 1}]]}`))
		}, "the key missing: "},
		{"a later version", func(t testing.TB) { Cases[any](t, source(`{"version": 2, "cases": {"form": "new"}}`)) }, "the file has version 2 of the format, and this version of goint knows only 1"},
		{"a wrong version", func(t testing.TB) { Cases[any](t, source(`{"version": "1", "cases": [1]}`)) }, "the version: "},
		{"nothing", func(t testing.TB) { Cases[any](t, source(`{"version": 1}`)) }, "it has no cases"},
		{"no cases", func(t testing.TB) { Cases[[]int](t, cases("[\n]")) }, "it has no cases, so the test would test nothing"},
		{"a field too much", func(t testing.TB) { Cases[[]rec](t, cases(`[{"a": 1}, {"a": 1, "b": 2}]`)) }, "text: "},
		{"a field too few", func(t testing.TB) { Cases[[]rec](t, cases(`[{"a": 1}, {}]`)) }, `text: the type has a field for /1/a, and the spec has nothing there`},
		{"a field too few with pointers", func(t testing.TB) { Cases[*[]*rec](t, cases(`[{"a": 1}, {}]`)) }, "a field for /1/a"},
		{"a table too few", func(t testing.TB) {
			Cases[struct {
				One []int `json:"one"`
				Two []int `json:"two"`
			}](t, cases(`{"one": [1]}`))
		}, "a field for /two"},
		{"right cases", func(t testing.TB) { Cases[[]rec](t, cases(`[{"a": 1}]`)) }, ""},
		{"an embedded map", func(t testing.TB) {
			Cases[struct {
				Rest  map[string]any `json:",embed"`
				Table []rec          `json:"table"`
			}](t, cases(`{"limit": 3, "table": [{"a": 1}], "z": 1}`))
		}, ""},
		{"a field too few after an embedded map", func(t testing.TB) {
			Cases[struct {
				Rest  map[string]any `json:",embed"`
				Table []rec          `json:"table"`
			}](t, cases(`{"limit": 3, "table": [{}]}`))
		}, "a field for /table/0/a"},
		{"a field too few in an embedded map of tables", func(t testing.TB) {
			Cases[struct {
				Limit  int              `json:"limit"`
				Tables map[string][]rec `json:",embed"`
			}](t, cases(`{"limit": 3, "one": [{"a": 1}], "two": [{}]}`))
		}, "a field for /two/0/a"},
		{"right tables in an embedded map", func(t testing.TB) {
			Cases[struct {
				Limit  int              `json:"limit"`
				Tables map[string][]rec `json:",embed"`
			}](t, cases(`{"limit": 3, "one": [{"a": 1}]}`))
		}, ""},
		{"null for the cases", func(t testing.TB) { Cases[[]rec](t, cases(`null`)) }, "it has no cases"},
		{"a list that decodes itself", func(t testing.TB) { Cases[ownList](t, cases(`[{}]`)) }, ""},
		{"a list that decodes itself, in a record", func(t testing.TB) {
			Cases[struct {
				One ownList `json:"one"`
			}](t, cases(`{"one": [{}]}`))
		}, ""},
		{"an empty list that decodes itself", func(t testing.TB) { Cases[ownList](t, cases(`[]`)) }, "it has no cases"},
		{"an empty list for a struct that decodes itself", func(t testing.TB) { Cases[decodesItself](t, cases(`[]`)) }, "it has no cases"},
		{"a history without a state", func(t testing.TB) { Histories[any](t, source(`{"version": 1, "histories": [[{"a": 1}], []]}`)) }, "history 1 has no state"},
		{"no history", func(t testing.TB) { Histories[any](t, source(`{"version": 1, "histories": []}`)) }, "it has no histories"},
		{"a field too few in a later state", func(t testing.TB) {
			Histories[struct {
				N []rec `json:"n"`
			}](t, source(`{"version": 1, "histories": [[{"n": []}, {"n": [{"a": 1}]}, {"n": [{"a": 1}, {}]}]]}`))
		}, "history 0, state 2: the type has a field for /n/1/a"},
		{"a field too few deep in a case", func(t testing.TB) {
			Cases[[]struct {
				In map[string]struct {
					Of []rec `json:"of"`
				} `json:"in"`
			}](t, cases(`[{"in": {"x": {"of": [{"a": 1}, {}]}}}]`))
		}, "a field for /0/in/x/of/1/a"},
		{"an embedded struct with a name", func(t testing.TB) {
			Cases[[]struct {
				did `json:"sub"`
				N   int `json:"n"`
			}](t, cases(`[{"n": 1}]`))
		}, "a field for /0/sub"},
		{"types that decode themselves", func(t testing.TB) {
			Cases[[]struct {
				Who  Variant         `json:"who"`
				List ownList         `json:"list"`
				Own  *decodesItself  `json:"own"`
				From decodesFrom     `json:"from"`
				Big  *big.Int        `json:"big"`
				Raw  jsontext.Value  `json:"raw"`
				Any  any             `json:"any"`
				Map  map[Variant]int `json:"map"`
			}](t, cases(`[{"who": {"B": 1}, "list": [{}], "own": {"x": 1}, "from": {"x": 1}, "big": 123456789012345678901234567890, "raw": {"y": 1}, "any": {"z": 1}, "map": {"A": 1}}]`))
		}, ""},
		{"plain cases", func(t testing.TB) { Cases[[]Variant](t, cases(`["A", {"B": 1}]`)) }, ""},
	} {
		got := failure(t, c.f)
		if c.want == "" && got != "" || !strings.Contains(got, c.want) {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}

func TestReplay(t *testing.T) {
	type state = map[string]any
	h := Histories[state](t, File("testdata/v1_histories.json"))[0]
	var calls []string
	replay := func(failAt string) string {
		calls = nil
		call := func(s string) error {
			calls = append(calls, s)
			if s == failAt {
				return errors.New("wrong")
			}
			return nil
		}
		return failure(t, func(t testing.TB) {
			h.Replay(t, func(n int) error { return call(fmt.Sprint("take ", n)) }, func(s state) error { return call(fmt.Sprint("compare ", s["did"], s["n"])) })
		})
	}
	if got := replay(""); got != "" || fmt.Sprint(calls) != "[compare init0 take 1 compare add1 take 2 compare take1 take 3 compare take1]" {
		t.Errorf("got %q, %v", got, calls)
	}
	const last = "\n  0: did = \"init\", n = 0, who = \"Nobody\"\n  1: did = \"add\", n = 1"
	if got := replay("compare add1"); !strings.HasPrefix(got, "state 1: wrong\n") || !strings.HasSuffix(got, last) || len(calls) != 3 {
		t.Errorf("got %q, %v", got, calls)
	}
	if got := replay("take 1"); !strings.HasPrefix(got, "state 1: wrong\n") || len(calls) != 2 {
		t.Errorf("got %q, %v", got, calls)
	}
	if got := replay("compare init0"); !strings.HasPrefix(got, "state 0: wrong\n") || len(calls) != 1 {
		t.Errorf("got %q, %v", got, calls)
	}
	if got := replay("take 3"); !strings.HasSuffix(got, "\n  3: nothing") {
		t.Errorf("got %q", got)
	}

	// The test ends or fails in one of the functions, and not with an error.
	for _, c := range []struct {
		end  bool
		at   string
		n    int
		text string
	}{{false, "take", 2, "state 2: the test failed here\n"}, {false, "compare", 1, "state 1: the test failed here\n"}, {true, "take", 2, ""}, {true, "compare", 0, ""}} {
		r := &recorder{TB: t}
		last := ""
		func() {
			defer func() { _ = recover() }()
			n := 0
			do := func(what string) error {
				last = fmt.Sprint(what, n)
				if what == c.at && n == c.n {
					if c.end {
						panic("the end")
					}
					r.failed = true
				}
				return nil
			}
			h.Replay(r, func(i int) error { n = i; return do("take") }, func(state) error { return do("compare") })
		}()
		if want := fmt.Sprintf("this was at state %d. The spec up to there", c.n); last != fmt.Sprint(c.at, c.n) || !strings.HasPrefix(r.text, c.text) || c.end != strings.HasPrefix(r.log, want) {
			t.Errorf("%+v: got %q and the log %q, and the last call was %s", c, r.text, r.log, last)
		}
	}
	// Another part of the test has failed before.
	r := &recorder{TB: t, failed: true}
	calls = nil
	h.Replay(r, func(int) error { calls = append(calls, "take"); return nil }, func(state) error { return nil })
	if len(calls) != 3 || r.text+r.log != "" {
		t.Errorf("got %v, %q, %q", calls, r.text, r.log)
	}
	long := History[int]{States: make([]int, 30), changes: make([]string, 30)}
	if got := failure(t, func(t testing.TB) {
		long.Replay(t, func(n int) error { return map[bool]error{n == 20: errors.New("wrong")}[true] }, func(int) error { return nil })
	}); strings.Count(got, "\n  ") != 11 || !strings.Contains(got, "\n  10: ") {
		t.Errorf("got %q", got)
	}
}

// TestSpec checks that a spec gives the same as the file that goint generate wrote for it.
func TestSpec(t *testing.T) {
	const dir = "../examples/login/"
	if got, want := Cases[any](t, Spec{File: dir + "login.qnt", Module: "login_cases"}), Cases[any](t, File(dir+"testdata/quint/cases.json")); !reflect.DeepEqual(got, want) {
		t.Errorf("cases: got %v, want %v", got, want)
	}
	if got, want := Histories[map[string]any](t, Spec{File: dir + "login.qnt", Module: "login_design"}), Histories[map[string]any](t, File(dir+"testdata/quint/histories.json")); !reflect.DeepEqual(got, want) {
		t.Errorf("histories: got %v, want %v", got, want)
	}

	outside := filepath.Join(t.TempDir(), "main.qnt")
	if err := os.WriteFile(outside, []byte("module main {\n  pure val cases = [1]\n}"), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		s    Source
		want string
	}{
		{File(filepath.Join(filepath.Dir(outside), "n.json")), "Let goint generate write the file into the module"},
		{File("../../goint/../none/a.json"), "is not in the Go module of the test"},
		{Spec{File: outside}, "is not in the Go module of the test"},
		{Spec{File: "../../goint/../none/a.qnt"}, "is not in the Go module of the test"},
		{Spec{File: "none.qnt"}, "none.qnt"},
		{Spec{File: dir + "login.qnt", Module: "none"}, "login.qnt, module none: "},
		{Spec{File: dir + "login.qnt", Module: "login"}, "the module login has no definition pure val cases"},
	} {
		if got := failure(t, func(t testing.TB) { Cases[any](t, c.s) }); !strings.Contains(got, c.want) {
			t.Errorf("%v: got %q, want %q", c.s, got, c.want)
		}
	}
}

type tables struct {
	One []rec          `json:"one"`
	Two map[string]rec `json:"two"`
}

// TestTables checks each form that a table can have: a case that lacks a field does not stay unseen, and neither does data without a case.
func TestTables(t *testing.T) {
	for _, c := range []struct {
		// right has cases, with R in the place of a record, and at is where it is.
		name, right, at string
		cases           func(testing.TB, Source)
	}{
		{"a list", `[{"a": 1}, R]`, "/1", func(t testing.TB, s Source) { Cases[[]rec](t, s) }},
		{"an array", `[{"a": 1}, R]`, "/1", func(t testing.TB, s Source) { Cases[[2]rec](t, s) }},
		{"pointers", `[{"a": 1}, R]`, "/1", func(t testing.TB, s Source) { Cases[*[]*rec](t, s) }},
		{"a map", `{"x": R}`, "/x", func(t testing.TB, s Source) { Cases[map[string]rec](t, s) }},
		{"a map with numbers", `{"7": R}`, "/7", func(t testing.TB, s Source) { Cases[map[int]*rec](t, s) }},
		{"a list of lists", `[[], [{"a": 1}, R]]`, "/1/1", func(t testing.TB, s Source) { Cases[[][]rec](t, s) }},
		{"a map of lists", `{"x": [R]}`, "/x/0", func(t testing.TB, s Source) { Cases[map[string][]rec](t, s) }},
		{"a record of tables", `{"one": [R], "two": {"k": {"a": 1}}}`, "/one/0", func(t testing.TB, s Source) { Cases[tables](t, s) }},
		{"its other table", `{"one": [{"a": 1}], "two": {"k": R}}`, "/two/k", func(t testing.TB, s Source) { Cases[tables](t, s) }},
		{"records in records", `{"deep": {"one": [R], "two": {"k": {"a": 1}}}}`, "/deep/one/0", func(t testing.TB, s Source) {
			Cases[struct {
				Deep *tables `json:"deep"`
			}](t, s)
		}},
		{"an embedded record", `{"one": [R], "two": {"k": {"a": 1}}}`, "/one/0", func(t testing.TB, s Source) { Cases[struct{ tables }](t, s) }},
	} {
		data := func(record string) source {
			return source(`{"version": 1, "cases": ` + strings.ReplaceAll(c.right, "R", record) + `}`)
		}
		if got := failure(t, func(t testing.TB) { c.cases(t, data(`{"a": 2}`)) }); got != "" {
			t.Errorf("%s: got %q for right cases", c.name, got)
		}
		if got, want := failure(t, func(t testing.TB) { c.cases(t, data(`{}`)) }), "text: the type has a field for "+c.at+"/a, and the spec has nothing there"; !strings.HasPrefix(got, want) {
			t.Errorf("%s: got %q for a case without a field, want %q", c.name, got, want)
		}
		for _, empty := range []string{"[]", "{}", "null"} {
			if got := failure(t, func(t testing.TB) { c.cases(t, source(`{"version": 1, "cases": `+empty+`}`)) }); !strings.Contains(got, "it has no cases, so the test would test nothing") {
				t.Errorf("%s: got %q for %s", c.name, got, empty)
			}
		}
	}
}

// TestSpecLimits checks that the search for a test ends at the limits.
func TestSpecLimits(t *testing.T) {
	old := limits
	defer func() { limits = old }()
	if old.MaxStates == 0 || old.MaxHeap == 0 {
		t.Errorf("there is no limit: %+v", old)
	}
	runs := func(t testing.TB) {
		Histories[map[string]any](t, Spec{File: "../examples/login/login.qnt", Module: "login_design"})
	}
	const large = "the model is too large to choose from all of its steps. Make it smaller, or set MaxStates"
	for _, c := range []struct {
		change func()
		want   string
	}{{func() {}, ""}, {func() { limits.MaxStates = 5 }, large}, {func() { limits.MaxHeap = 1 }, "goint stopped at the limit on the memory"}} {
		limits = old
		c.change()
		want := c.want
		if got := failure(t, runs); want == "" && got != "" || !strings.Contains(got, want) {
			t.Errorf("got %q, want %q", got, want)
		}
	}
	limits = old

	// With MaxStates, it uses random runs instead, and says so.
	for states, sample := range map[int]bool{9: true, 10: false} {
		r := &recorder{TB: t}
		s := Spec{File: "testdata/steps.qnt", MaxStates: states, MaxSteps: 500}
		all := Histories[map[string]any](r, s)
		steps := 0
		for _, h := range all {
			steps += len(h.States) - 1
		}
		if (steps == 500) != sample || strings.Contains(r.log, "testdata/steps.qnt: the model is too large") != sample {
			t.Errorf("%d states: got %d steps, and the log %q", states, steps, r.log)
		}
	}
	if got := failure(t, func(t testing.TB) { Histories[any](t, Spec{File: "testdata/steps.qnt", MaxStates: -1}) }); !strings.Contains(got, "MaxStates is -1") {
		t.Errorf("got %q", got)
	}
}

// TestSpecTurns checks that tests at the same time do not take the memory from each other. It would turn some of their models into ones that are too large.
func TestSpecTurns(t *testing.T) {
	old := limits
	defer func() { limits = old }()
	limits.MaxHeap = 50 << 20
	t.Run("all", func(t *testing.T) {
		for i := range 6 {
			t.Run(fmt.Sprint(i), func(t *testing.T) {
				t.Parallel()
				r := &recorder{TB: t}
				Histories[map[string]any](r, Spec{File: "testdata/grid.qnt", MaxSteps: 2000, MaxStates: 1_000_000})
				if strings.Contains(r.log, "random runs") {
					t.Errorf("got the log %q", r.log)
				}
			})
		}
	})
}

// TestUnchecked checks that a test hears of the invariants that nobody has checked for its histories.
func TestUnchecked(t *testing.T) {
	r := &recorder{TB: t}
	Histories[map[string]any](r, Spec{File: "testdata/prefix.qnt", Module: "runs"})
	if want := "testdata/prefix.qnt, module runs: not checked for these histories, since an import hides them or gives them a prefix: d::small"; r.log != want {
		t.Errorf("got %q, want %q", r.log, want)
	}
}

// TestSteps checks the steps, from a spec and from a file.
func TestSteps(t *testing.T) {
	type state struct {
		N   int     `json:"n"`
		Who Variant `json:"who"`
	}
	type add struct {
		By int     `json:"by"`
		Of Variant `json:"of"`
	}
	h := Histories[state](t, File("testdata/v1_steps.json"))[0]
	var in add
	if err := h.Steps[1].With(&in); err != nil || in != (add{2, `Holds(["ann",2])`}) {
		t.Errorf("got %+v, %v", in, err)
	}
	if len(h.Steps) != len(h.States) || h.Steps[0].Action != "" || h.Steps[1].Action != "add" || h.Steps[2].Action != "wait" {
		t.Errorf("got the steps %v", h.Steps)
	}
	if err := h.Steps[2].With(&struct{}{}); err != nil {
		t.Errorf("no data: %v", err)
	}
	// Nothing of another step stays.
	old := map[string]string{"a": "x"}
	if err := h.Steps[2].With(&old); err != nil || len(old) != 0 {
		t.Errorf("got %v, %v", old, err)
	}
	if err := errors.Join(h.Steps[1].With(add{}), h.Steps[1].With((*add)(nil))); err == nil || strings.Count(err.Error(), "\n") != 1 {
		t.Errorf("the pointers lead nowhere: got %v", err)
	}
	for want, to := range map[string]any{
		"the data of the action add: ": &struct {
			By int `json:"by"`
		}{},
		"the data of the action add: the type has a field for /left, and the spec has nothing there": &struct {
			add
			Left int `json:"left"`
		}{},
	} {
		if err := h.Steps[1].With(to); err == nil || !strings.HasPrefix(err.Error(), want) {
			t.Errorf("%T: got %v, want %s", to, err, want)
		}
	}
	// These are steps of a spec with //goint:refuses and //goint:answer.
	marked := Histories[state](t, source(`{"version": 1, "histories": [[{"n": 0, "who": "Nobody"},
		{"step": {"action": "add", "with": {}, "refused": ["too late", "too many"]}}, {"step": {"action": "add", "with": {}, "answer": {"ok": true}}, "n": 1}]]}`))[0].Steps
	var answer struct {
		OK bool `json:"ok"`
	}
	if len(marked[1].Refused) != 2 || len(marked[2].Refused) != 0 || marked[2].Answer(&answer) != nil || !answer.OK {
		t.Errorf("got %v and the answer %v", marked, answer)
	}
	for want, err := range map[string]error{
		"the action add has no answer": marked[1].Answer(&answer),
		"the answer of the action add: the type has a field for /left": marked[2].Answer(&struct {
			OK   bool `json:"ok"`
			Left int  `json:"left"`
		}{}),
		"the answer of the action add: ": marked[2].Answer(nil),
	} {
		if err == nil || !strings.HasPrefix(err.Error(), want) {
			t.Errorf("got %v, want %s", err, want)
		}
	}
	if got, want := fmt.Sprint(marked[1], "; ", marked[2]), `add {} (refused: too late, too many); add {} (answer: {"ok": true})`; got != want {
		t.Errorf("got %s, want %s", got, want)
	}

	const last = "\n  1: add {\"by\": 2, \"of\": {\"Holds\": [\"ann\", 2]}}: n = 2\n  2: wait {}: nothing"
	if got := failure(t, func(t testing.TB) {
		h.Replay(t, func(n int) error {
			if n == 2 {
				return errors.New("wrong")
			}
			return nil
		}, func(state) error { return nil })
	}); !strings.HasSuffix(got, last) {
		t.Errorf("got %q, want the end %q", got, last)
	}

	// With a limit, the log says what is missing. Without one, there is room for everything.
	type counter struct {
		N int `json:"n"`
	}
	for _, c := range []struct {
		limit int
		// fatal is how the test ends, and log is what it says before.
		fatal, log string
	}{
		{0, "", "no step can notice these mutants: it counts too far"},
		{43, "", "no step can notice these mutants: it counts too far"},
		{40, "", "testdata/steps.qnt: 6% of the pairs of facts do not fit into 40 steps. 43 have room for all of them"},
		{37, "testdata/steps.qnt: the histories need 38 steps to have each mutant and each fact once, and the limit is 37. Set MaxSteps to 38 or more.", ""},
	} {
		var logs string
		steps := 0
		got := failure(t, func(r testing.TB) {
			defer func() { logs = strings.Join(r.(*recorder).logs, "\n") }()
			for _, h := range Histories[counter](r, Spec{File: "testdata/steps.qnt", MaxSteps: c.limit}) {
				steps += len(h.Steps) - 1
			}
		})
		if !strings.HasPrefix(got, c.fatal) || (got == "") != (c.fatal == "") || !strings.Contains(logs, c.log) || strings.Contains(logs, "do not fit") != (c.limit == 40) {
			t.Errorf("limit %d: got %q, and the log %q", c.limit, got, logs)
		}
		if got == "" && (steps == 0 || c.limit > 0 && steps > c.limit) {
			t.Errorf("limit %d: got %d steps", c.limit, steps)
		}
		if strings.Contains(logs, "are missing in these histories") {
			t.Errorf("limit %d: the log says it twice: %q", c.limit, logs)
		}
	}

	// A file says it, too.
	r := &recorder{TB: t}
	Histories[counter](r, source(`{"version": 1, "missing": {"pairs": 2, "of": 90}, "histories": [[{"n": 0}, {"n": 1}]]}`))
	if want := "2 of the 90 pairs of facts are missing in these histories"; !strings.Contains(r.log, want) {
		t.Errorf("got the log %q, want %q", r.log, want)
	}
}

// TestSpecNeedsMore checks that a test fails if not all pairs fit into the default limit. Nobody reads the log of a test that passes.
func TestSpecNeedsMore(t *testing.T) {
	got := failure(t, func(t testing.TB) { Histories[map[string]any](t, Spec{File: "testdata/grid.qnt"}) })
	if want := " of the pairs of facts do not fit into 100000 steps. Set MaxSteps to 270300 to have all of them, or to 100000 to accept this."; !strings.Contains(got, want) {
		t.Errorf("got %q, want %q", got, want)
	}
}

// ownList is a list with a method to decode it, which can also fill what the data has not.
type ownList []rec

func (l *ownList) UnmarshalJSON(b []byte) error {
	var all []map[string]any
	*l = nil
	return json.Unmarshal(b, &all)
}

// TestElsewhere checks that the module of the test counts, and not the directory that the test has gone to.
func TestElsewhere(t *testing.T) {
	outside := t.TempDir()
	for name, text := range map[string]string{"main.qnt": "module main {\n  pure val cases = [1]\n}", "n.json": `{"version": 1, "cases": [1]}`, "go.mod": "module other\n"} {
		if err := os.WriteFile(filepath.Join(outside, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	here := start
	t.Chdir(outside)
	for _, s := range []Source{Spec{File: "main.qnt"}, File("n.json"), Spec{File: filepath.Join(outside, "main.qnt")}} {
		if got := failure(t, func(t testing.TB) { Cases[[]int](t, s) }); !strings.Contains(got, "is not in the Go module of the test, "+filepath.Dir(here)) {
			t.Errorf("%v: got %q", s, got)
		}
	}
	if got := failure(t, func(t testing.TB) { Cases[any](t, File(filepath.Join(here, "testdata", "v1_cases.json"))) }); got != "" {
		t.Errorf("in the module: got %q", got)
	}
	// Without a module, such as for a test that was compiled before, everything is allowed.
	if err := os.Remove("go.mod"); err != nil {
		t.Fatal(err)
	}
	if root, err := paths.Above(outside, "go.mod"); err != nil || root != "" {
		t.Skipf("the directory for tests is in a module: %s, %v", root, err)
	}
	defer func() { start = here }()
	start = outside
	for _, s := range []Source{Spec{File: "main.qnt"}, File("n.json")} {
		if got := failure(t, func(t testing.TB) { Cases[[]int](t, s) }); got != "" {
			t.Errorf("%v without a module: got %q", s, got)
		}
	}
}

// TestLinks checks that the file that mbt opens is the one that go test looks at, and that no link leads to one that go test does not look at.
func TestLinks(t *testing.T) {
	outside, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	module := filepath.Join(outside, "module")
	for name, text := range map[string]string{"module/go.mod": "module m\n", "module/p/n.json": `{"version": 1, "cases": [1]}`, "n.json": `{"version": 1, "cases": [2]}`, "more/n.json": `{"version": 1, "cases": [3]}`} {
		path := filepath.Join(outside, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for name, to := range map[string]string{"module/p/link": outside + "/more", "alias": module} {
		if err := os.Symlink(filepath.FromSlash(to), filepath.Join(outside, filepath.FromSlash(name))); err != nil {
			t.Skipf("without links: %v", err)
		}
	}
	here := start
	defer func() { start = here }()
	for _, start = range []string{filepath.Join(module, "p"), filepath.Join(outside, "alias", "p")} {
		for _, in := range []string{module, filepath.Join(outside, "alias")} {
			t.Chdir(filepath.Join(in, "p"))
			for path, want := range map[string]int{"n.json": 1, "link/../n.json": 1, "link/n.json": 3, "../../more/n.json": 0, "../../n.json": 0, filepath.Join(module, "p", "n.json"): 1, filepath.Join(outside, "alias", "p", "n.json"): 1, filepath.Join(outside, "n.json"): 0} {
				// Only the text of the path counts.
				if abs, err := filepath.Abs(path); err != nil || !strings.HasPrefix(abs, filepath.Dir(start)+string(filepath.Separator)) {
					want = 0
				}
				var out []int
				got := failure(t, func(t testing.TB) { out = Cases[[]int](t, File(filepath.FromSlash(path))) })
				if want == 0 && !strings.Contains(got, "is not in the Go module of the test") || want > 0 && (got != "" || out[0] != want) {
					t.Errorf("from %s, in %s, %s: got %v, %q", start, in, path, out, got)
				}
			}
		}
	}
}
