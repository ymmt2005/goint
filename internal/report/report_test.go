package report

import (
	"math/rand/v2"
	"regexp"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/value"
)

// random returns a value of one of the types that a spec can have. The same kind gives the same type, but for the tag of a
// variant.
func random(r *rand.Rand, kind int) value.Value {
	many := func(kind int) []value.Value {
		var out []value.Value
		for range r.IntN(4) {
			out = append(out, random(r, kind))
		}
		return out
	}
	switch kind {
	case 0:
		return value.Int(r.IntN(3))
	case 1:
		return value.NewStr([]string{"", "a", "bc"}[r.IntN(3)])
	case 2:
		return value.NewSet(many(r.IntN(2) * 6)...)
	case 3:
		return value.NewList(many(4)...)
	case 4:
		return value.NewTuple(random(r, 0), random(r, 6))
	case 5:
		keys := many(0)
		var vals []value.Value
		for range keys {
			vals = append(vals, random(r, 7))
		}
		return value.NewMap(keys, vals)
	case 6:
		return value.NewRecord(value.ShapeOf("by", "left"), []value.Value{random(r, 1), random(r, 0)})
	case 7:
		switch r.IntN(4) {
		case 0:
			return value.NewVariant("Idle", value.Unit)
		case 1:
			return value.NewVariant("Some", random(r, 0))
		case 2:
			return value.NewVariant("Busy", random(r, 6))
		}
		return value.NewVariant("Done", random(r, 6))
	}
	return value.NewRecord(value.ShapeOf("all", "names", "owner"), []value.Value{random(r, 5), random(r, 3), random(r, 7)})
}

func describe(a, b value.Value) string {
	var out []string
	for _, c := range changes("x", a, b) {
		out = append(out, c.String())
	}
	return strings.Join(out, "\n")
}

// TestChangesAreComplete checks that the changes hide nothing: if a value can become two different ones, the changes differ,
// and they are empty only for the value itself.
func TestChangesAreComplete(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	for i := range 200_000 {
		kind := i % 9
		a, b, c := random(r, kind), random(r, kind), random(r, kind)
		if got := describe(a, b); (got == "") != value.Equal(a, b) {
			t.Fatalf("from %v to %v: %q", a, b, got)
		}
		if value.Equal(b, c) {
			continue
		}
		if x, y := describe(a, b), describe(a, c); x == y {
			t.Fatalf("from %v, the changes to %v and to %v are the same:\n%s", a, b, c, x)
		}
	}
}

// TestChanges checks how changes look.
func TestChanges(t *testing.T) {
	n := func(is ...int) []value.Value {
		var out []value.Value
		for _, i := range is {
			out = append(out, value.Int(i))
		}
		return out
	}
	long := value.NewStr(strings.Repeat("long ", 12))
	for _, c := range []struct {
		name string
		a, b value.Value
		want string
	}{
		{"sets with common elements", value.NewSet(n(1, 2)...), value.NewSet(n(2, 3)...), "x: removed 1\nx: added 3"},
		{"sets without", value.NewSet(n(1, 2)...), value.NewSet(n(3, 4)...), "x: Set(1, 2) -> Set(3, 4)"},
		{"a set that was empty", value.NewSet(), value.NewSet(n(3, 4)...), "x: added 3\nx: added 4"},
		{"a longer list", value.NewList(n(1, 2)...), value.NewList(n(1, 5, 3)...), "x[1]: 2 -> 5\nx[2]: added 3"},
		{"a shorter list", value.NewList(n(1, 2)...), value.NewList(n(2)...), "x: [1, 2] -> [2]"},
		{"maps", value.NewMap(n(1, 2), n(0, 0)), value.NewMap(n(2, 3), n(7, 7)), "x.get(1): removed 0\nx.get(2): 0 -> 7\nx.get(3): added 7"},
		{"another variant", value.NewVariant("A", value.Unit), value.NewVariant("B", value.Int(1)), "x: A -> B(1)"},
		{"long values", long, value.NewStr(""), "x: " + long.String() + ` -> ""`},
		{"longer values", long, value.NewStr(strings.Repeat("LONG ", 12)), "x:\n    " + long.String() + "\n    -> " + strings.ToUpper(long.String())},
		{"an infinite set", value.Integers, value.NewSet(n(1)...), "x: Int -> Set(1)"},
	} {
		if got := describe(c.a, c.b); got != c.want {
			t.Errorf("%s:\n%s\nwant:\n%s", c.name, got, c.want)
		}
	}
}

var lastComma = regexp.MustCompile(`,([)}\]])`)

// plain leaves out what only depends on how a value is broken into lines.
func plain(s string) string {
	return lastComma.ReplaceAllString(strings.Join(strings.Fields(s), ""), "$1")
}

// TestPretty checks that a value on several lines is the same as on one, and that no line is too long without need.
func TestPretty(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	broken := 0
	for range 20_000 {
		v := random(r, 8)
		got := pretty(v, 2, 10)
		if plain(got) != plain(v.String()) {
			t.Fatalf("%v becomes\n%s", v, got)
		}
		if !strings.Contains(got, "\n") {
			continue
		}
		broken++
		for i, line := range strings.Split(got, "\n") {
			if n := utf8.RuneCountInString(line); n > width+1 {
				t.Fatalf("line %d has %d characters:\n%s", i, n, got)
			}
		}
	}
	if broken < 100 {
		t.Errorf("only %d values were long", broken)
	}
}

// TestNames checks that a short name never stands for two definitions.
func TestNames(t *testing.T) {
	p := &core.Program{Names: []string{"init", "b::init", "main::b::step", "main::b::go::m"}}
	for _, v := range []string{"n", "b::n", "main::b::m", "main::a::x::k", "main::c::x::k"} {
		p.Vars = append(p.Vars, &core.Var{Name: v})
	}
	names := NewNames(p)
	for full, want := range map[string]string{
		"n": "n", "b::n": "b::n", "main::a::x::k": "a::x::k", "main::c::x::k": "c::x::k",
		"init": "init", "b::init": "b::init", "main::b::step": "step", "main::b::m": "b::m", "main::b::go::m": "go::m", "local": "local",
	} {
		if got := names.Of(full); got != want {
			t.Errorf("%s is %s, want %s", full, got, want)
		}
	}
	seen := map[string]string{}
	for full, short := range names {
		if other, ok := seen[short]; ok {
			t.Errorf("%s stands for %s and %s", short, full, other)
		}
		seen[short] = full
	}
}

// TestSame checks that traces are the same only if they also go on in the same way.
func TestSame(t *testing.T) {
	trace := func(back int, states ...value.Value) *check.Trace {
		t := &check.Trace{}
		for _, s := range states {
			t.States = append(t.States, []value.Value{s})
		}
		if back >= 0 {
			t.Loop = &check.Loop{Back: back}
		}
		return t
	}
	x, y := value.Bool(false), value.Bool(true)
	all := []*check.Trace{trace(-1, x), trace(-1, y), trace(-1, x, y), trace(0, x), trace(0, x, y), trace(1, x, y)}
	for i, a := range all {
		for j, b := range all {
			if Same(a, b) != (i == j) {
				t.Errorf("%d and %d: %v", i, j, i != j)
			}
		}
	}
}
