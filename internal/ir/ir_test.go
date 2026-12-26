package ir

import (
	"fmt"
	"strings"
	"testing"
)

const body = `{"kind":"bool","value":true}`

func file(declarations ...string) string {
	return fmt.Sprintf(`{"errors":[],"modules":[{"name":"m","declarations":[%s]}]}`, strings.Join(declarations, ","))
}

func def(name, expr string) string {
	return fmt.Sprintf(`{"kind":"def","name":%q,"qualifier":"val","expr":%s}`, name, expr)
}

func name(n string) string { return fmt.Sprintf(`{"kind":"name","name":%q}`, n) }

func TestReadRefuses(t *testing.T) {
	for _, c := range []struct{ file, want string }{
		{`{`, "no output of quint compile"},
		{`{"errors":[{"explanation":"bad thing"}],"modules":[]}`, "bad thing"},
		{`{"errors":[],"modules":[]}`, "one flat module"},
		{`{"errors":[],"modules":[{"name":"a"},{"name":"b"}]}`, "one flat module"},
		{file(`{"kind":"const","name":"N"}`), "constant N"},
		{file(`{"kind":"assume","name":"a"}`), "assumption a has no body"},
		{file(`{"kind":"import"}`), "unknown declaration import"},
		{file(`{"kind":"def","name":"x","qualifier":"val"}`), "x has no body"},
	} {
		if _, err := Read(strings.NewReader(c.file)); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: got %v, want an error with %q", c.file, err, c.want)
		}
	}
}

func TestFind(t *testing.T) {
	spec, err := Read(strings.NewReader(file(def("m::a::inv", body), def("m::b::inv", body), def("m::other", body), def("own", body),
		def("q::inv", fmt.Sprintf(`{"kind":"app","opcode":"and","args":[%s,%s]}`, name("m::b::inv"), name("own"))))))
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct{ name, err, given string }{
		{"own", "", "own"},
		{"m::a::inv", "", ""},
		{"m::b::inv", "", "m::b::inv"},
		// Find must not guess, even if there is only one.
		{"inv", "m::a::inv or m::b::inv", "m::b::inv"},
		{"other", "such as m::other", ""},
		{"nothing", "no definition nothing", ""},
	} {
		if err := spec.Find(c.name); (err == nil) != (c.err == "") || err != nil && !strings.Contains(err.Error(), c.err) {
			t.Errorf("Find(%s): got %v, want %q", c.name, err, c.err)
		}
		if got, err := spec.Given(c.name); got != c.given || (err == nil) != (c.given != "") {
			t.Errorf("Given(%s): got %q and %v, want %q", c.name, got, err, c.given)
		}
	}

	spec, err = Read(strings.NewReader(file(def("m::a::inv", body), def("m::b::inv", body),
		def("q::inv", fmt.Sprintf(`{"kind":"app","opcode":"and","args":[%s,%s]}`, name("m::a::inv"), name("m::b::inv"))))))
	if err != nil {
		t.Fatal(err)
	}
	if got, err := spec.Given("inv"); err == nil {
		t.Errorf("got %q for a name with two meanings", got)
	}

	// A single one is not inside an and.
	spec, err = Read(strings.NewReader(file(def("m::a::inv", body), def("m::b::inv", body), def("q::inv", name("m::a::inv")))))
	if err != nil {
		t.Fatal(err)
	}
	if got, err := spec.Given("inv"); got != "m::a::inv" {
		t.Errorf("got %q and %v", got, err)
	}
}
