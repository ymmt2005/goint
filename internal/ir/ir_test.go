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
		{file(`{"kind":"assume","name":"a"}`), "assume"},
		{file(`{"kind":"import"}`), "unknown declaration import"},
		{file(`{"kind":"def","name":"x","qualifier":"val"}`), "x has no body"},
	} {
		if _, err := Read(strings.NewReader(c.file)); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: got %v, want an error with %q", c.file, err, c.want)
		}
	}
}

func TestFind(t *testing.T) {
	inv := func(names ...string) string {
		for i, n := range names {
			names[i] = name(n)
		}
		return def("q::inv", fmt.Sprintf(`{"kind":"app","opcode":"and","args":[%s]}`, strings.Join(names, ",")))
	}
	two := []string{def("m::a::inv", body), def("m::b::inv", body)}
	for _, c := range []struct {
		title        string
		declarations []string
		want, err    string
	}{
		{"own name", append(two, def("inv", body), inv("inv")), "inv", ""},
		{"Quint resolved it", append(two, inv("m::a::inv")), "m::a::inv", ""},
		{"with others", append(two, def("other", body), inv("other", "m::b::inv")), "m::b::inv", ""},
		// The one that inv stands for may be missing, since nothing uses it.
		{"only one is left", []string{def("m::b::inv", body)}, "", "m::b::inv"},
		{"two are left", two, "", "m::a::inv or m::b::inv"},
		{"both are invariants", append(two, inv("m::a::inv", "m::b::inv")), "", "m::a::inv or m::b::inv"},
		{"nothing", []string{def("x", body), inv("x")}, "", "no definition inv"},
	} {
		spec, err := Read(strings.NewReader(file(c.declarations...)))
		if err != nil {
			t.Fatal(err)
		}
		got, err := spec.Find("inv")
		if got != c.want || (err == nil) != (c.err == "") || err != nil && !strings.Contains(err.Error(), c.err) {
			t.Errorf("%s: got %q and the error %v, want %q and %q", c.title, got, err, c.want, c.err)
		}
	}
}
