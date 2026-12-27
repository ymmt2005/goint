package conformance

import (
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/syntax"
)

// equals is the sign between the head of a definition and its body.
var equals = regexp.MustCompile(`[^=<>!]=[^=>]`)

// withBlocks writes def f(k) = e as def f = { val zero = 1; (k) => e }, for all definitions with parameters, also those in expressions. This is the
// same operator. Among them are operators that take actions.
func withBlocks(t *testing.T, text string) (out string, changed int) {
	f, err := syntax.Parse("main.qnt", text)
	if err != nil {
		t.Fatal(err)
	}
	type edit struct {
		from, to int
		text     string
	}
	var edits []edit
	change := func(d *syntax.Decl) {
		if d.Kind != syntax.OpDef || d.Expr == nil || d.Expr.Kind != syntax.Lambda || !strings.HasPrefix(text[d.Pos.Offset:], strings.Replace(d.Qualifier, "pure", "pure ", 1)+" "+d.Name+"(") {
			return
		}
		from := d.Pos.Offset + strings.Index(text[d.Pos.Offset:], d.Name+"(") + len(d.Name)
		at, depth := from, 0
		for {
			switch text[at] {
			case '(':
				depth++
			case ')':
				depth--
			}
			if at++; depth == 0 {
				break
			}
		}
		at += equals.FindStringIndex(text[at-1:])[0] + 1
		var params []string
		for _, p := range d.Expr.Params {
			params = append(params, p.Name)
		}
		end := d.Pos.Offset + len(strings.TrimRight(text[d.Pos.Offset:d.End], "; \n"))
		// In the second form, the block has a definition of its own, and gives its name.
		before, after := "", ") }"
		if changed%2 == 1 {
			before, after = "{ "+strings.Replace(d.Qualifier, "pure", "pure ", 1)+" given = ", ") given } }"
		}
		edits = append(edits, edit{from, at + 1, " = { val zero = 1; " + before + "(" + strings.Join(params, ", ") + ") => ("}, edit{end, end, after})
		changed++
	}
	var walk func(e *syntax.Expr)
	walk = func(e *syntax.Expr) {
		if e == nil {
			return
		}
		if e.Kind == syntax.Let {
			change(e.Def)
			walk(e.Def.Expr)
		}
		for _, a := range e.Args {
			walk(a)
		}
		walk(e.Body)
	}
	for _, m := range f.Modules {
		for _, d := range m.Decls {
			// chosen needs the types of its parameters, which are not kept here.
			if d.Name != "second" && d.Name != "chosen" {
				change(d)
				walk(d.Expr)
			}
		}
	}
	// Of two edits at one place, the one of the inner definition comes first.
	slices.SortStableFunc(edits, func(a, b edit) int { return a.from - b.from })
	last := 0
	for _, e := range edits {
		out += text[last:e.from] + e.text
		last = e.to
	}
	out += text[last:]
	return out, changed
}

// TestBlocks checks that an operator is the same if a definition gives it in another way.
func TestBlocks(t *testing.T) {
	t.Parallel()
	changed := 0
	for seed := range uint64(350) {
		m := specgen.NewModel(5000+seed, specgen.Options{Depth: 3, Passed: true, Nested: true, Tests: 4})
		wantStates, err := verifyModel(t, m)
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		wantTests, err := testsOf(t, m)
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		other := *m
		other.Files = map[string]string{}
		n := 0
		for _, name := range slices.Sorted(maps.Keys(m.Files)) {
			text, k := withBlocks(t, m.Files[name])
			other.Files[name] = text
			n += k
		}
		states, err := verifyModel(t, &other)
		if err != nil {
			t.Errorf("seed %d: %v\n%s", seed, err, allFiles(&other))
			continue
		}
		tests, err := testsOf(t, &other)
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		if !slices.Equal(states, wantStates) || !slices.Equal(tests, wantTests) {
			t.Errorf("seed %d: got %v and %v, want %v and %v\n%s", seed, states, tests, wantStates, wantTests, allFiles(&other))
		}
		changed += n
	}
	if changed < 1000 {
		t.Errorf("only %d operators changed", changed)
	}
}

// TestBlocksOfValues is TestBlocks for expressions.
func TestBlocksOfValues(t *testing.T) {
	t.Parallel()
	changed := 0
	for seed := range uint64(250) {
		v := specgen.NewValues(5000+seed, 25, 4, false)
		if seed%2 == 1 {
			v = specgen.NewLibrary(5000+seed, 25, 3)
		}
		want, err := Evaluate(v)
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		other := *v
		n := 0
		other.Text, n = withBlocks(t, v.Text)
		got, err := Evaluate(&other)
		if err != nil {
			t.Errorf("seed %d: %v\n%s", seed, err, other.Text)
			continue
		}
		for _, name := range v.Names {
			if fmt.Sprint(got[name]) != fmt.Sprint(want[name]) {
				t.Errorf("seed %d: %s is %v, want %v\n%s", seed, name, got[name], want[name], other.Text)
			}
		}
		changed += n
	}
	if changed < 1000 {
		t.Errorf("only %d operators changed", changed)
	}
}
