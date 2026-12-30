package syntax

import (
	"errors"
	"fmt"
	"slices"
	"strings"
	"testing"
	"time"
)

// TestErrors checks the place, the code and the text of a mistake.
func TestErrors(t *testing.T) {
	for _, c := range []struct{ src, want string }{
		{"module m {\n  val a = 1 +\n}", "x.qnt:3:1: [QNT000] expected an expression, but found '}'"},
		{"module m {\n  val a = (1, 2\n  val b = 3\n}", "x.qnt:3:3: [QNT000] expected ')', but found 'val'"},
		{"module m { val a = 1 = 2 }", "x.qnt:1:22: [QNT006] unexpected '=', did you mean '=='?"},
		{"module m { type t = { a: int }\n type T = List[a] }", "x.qnt:1:12: [QNT007] type names must start with an uppercase letter\nx.qnt:2:2: [QNT014] the type variables a are unbound. To fix it, write type T[a]"},
		{"module m { var x: Map[int, Set[str]] }", "x.qnt:1:19: [QNT015] Use 'int -> Set[str]' instead of 'Map[int, Set[str]]' for map types"},
		{"module m { val match = 1 }", "x.qnt:1:16: [QNT008] Reserved keyword 'match' cannot be used as an identifier."},
		{"module m { val a = \"text }", "x.qnt:1:20: [QNT000] this string has no end"},
		{"module m { val a = é }", "x.qnt:1:20: [QNT000] unexpected character 'é'"},
		// The reading that gets farthest says what is wrong.
		{"module m {\n def f(a) = {\n val b = a\n and { b, }, }\n}", "x.qnt:4:12: [QNT000] expected '}', but found ','"},
		{"module m {\n def f(a) = {\n val b = a\n val c = b\n }\n}", "x.qnt:5:2: [QNT000] expected an expression after the definition, but found '}'"},
	} {
		_, err := Parse("x.qnt", c.src)
		if es := (Errors)(nil); !errors.As(err, &es) || !strings.HasPrefix(err.Error(), c.want) {
			t.Errorf("%s\n got %v\nwant %s", c.src, err, c.want)
		}
	}
}

func TestPositions(t *testing.T) {
	src := "/// The module.\nmodule m {\n  /// The answer.\n  /// Really.\n  val a = f(1,\n    22) + 3\n}\n"
	f, err := Parse("x.qnt", src)
	if err != nil {
		t.Fatal(err)
	}
	m := f.Modules[0]
	d := m.Decls[0]
	if m.Doc != "The module." || d.Doc != "The answer.\nReally." {
		t.Errorf("the comments are %q and %q", m.Doc, d.Doc)
	}
	at := func(s Span) string { return src[s.Pos.Offset:s.End] }
	for _, c := range []struct {
		s          Span
		text, want string
	}{
		{d.Span, "val a = f(1,\n    22) + 3", "x.qnt:5:3"},
		{d.Expr.Args[0].Span, "f(1,\n    22)", "x.qnt:5:11"},
		{d.Expr.Args[0].Args[1].Span, "22", "x.qnt:6:5"},
	} {
		if at(c.s) != c.text || c.s.Pos.String() != c.want {
			t.Errorf("got %q at %v, want %q at %s", at(c.s), c.s.Pos, c.text, c.want)
		}
	}
}

// TestManyReadings has a mistake after many places where a definition could end.
func TestManyReadings(t *testing.T) {
	src := "module m { val x = " + strings.Repeat("{ val a = f (1) (2) [3] - 4 and { 5 } ", 60) + "}"
	start := time.Now()
	if _, err := Parse("x.qnt", src); err == nil {
		t.Error("no error")
	}
	if d := time.Since(start); d > 5*time.Second {
		t.Errorf("it took %v", d)
	}
}

// FuzzParse checks that no text makes the parser panic.
func FuzzParse(f *testing.F) {
	f.Add("module m { val a = { val (b, _) = f (1)._1 match x { A(y) => [y] | _ => { ...b, c: 1 } } } }")
	f.Add("module m { type T[a] = A({ b: a -> int | r }) | B import m(N = 1).* from \"x\" }")
	f.Add("/// a\nmodule a::b { pure def f(a: int, _: (int) => T[a],): bool = a' = -0x1F ^ 2 }")
	f.Fuzz(func(t *testing.T, src string) {
		if file, err := Parse("x", src); err == nil && len(file.Modules) == 0 {
			t.Error("no module and no error")
		}
	})
}

// TestDeepReadings parses valid text that needs many tries, in one declaration and in all together.
func TestDeepReadings(t *testing.T) {
	// block has a definition and a body in parentheses on each level, which first look like a call.
	block := func(calls, depth int) string {
		text := "true"
		for range depth {
			text = "{ val a = x\n(a >= 0" + strings.Repeat(" and ok(x + 0)", calls) + " and " + text + ") }"
		}
		return text
	}
	for _, c := range []struct{ calls, depth, declarations int }{
		{5, 6, 1}, {20, 4, 1}, {10, 3, 20}, {20, 1, 600},
	} {
		var b strings.Builder
		b.WriteString("module m {\n")
		for i := range c.declarations {
			fmt.Fprintf(&b, "val inv%d = %s\n", i, block(c.calls, c.depth))
		}
		b.WriteString("}\n")
		if _, err := Parse("x.qnt", b.String()); err != nil {
			t.Errorf("%+v: %v", c, err)
		}
	}
}

func TestSplitExprs(t *testing.T) {
	for src, want := range map[string][]string{
		"a":                              {"a"},
		" a , b":                         {"a", "b"},
		"(a or b) and c, (d)":            {"(a or b) and c", "(d)"},
		"f(a, b), [1, 2] == x, {a, b}.c": {"f(a, b)", "[1, 2] == x", "{a, b}.c"},
		`s == "a, (b // ", c`:            {`s == "a, (b // "`, "c"},
		"a,":                             {"a"},
		"a,,b":                           {"a", "", "b"},
		",a":                             {"", "a"},
		" ":                              nil,
		"// a":                           nil,
		// A comment must not hide the comma or the bracket after it.
		"a // it's (1, b":                   {"a"},
		"a, // the \"first\n b /* (, */ ,c": {"a", "b", "c"},
		"\n a,  /// always, true\n b\n":     {"a", "b"},
		"a /* , */ + 1, b":                  {"a /* , */ + 1", "b"},
	} {
		if got, err := SplitExprs("x", src); err != nil || !slices.Equal(got, want) {
			t.Errorf("%q: got %q, %v, want %q", src, got, err, want)
		}
	}
	for _, src := range []string{`a, "b`, "a /* b, c", "a, #"} {
		if got, err := SplitExprs("x", src); err == nil {
			t.Errorf("%q: got %q", src, got)
		}
	}
}

func TestComments(t *testing.T) {
	for src, want := range map[string][]string{
		"":                         nil,
		"a //b\nc":                 {"//b"},
		"a ///b\nc//":              {"///b", "//"},
		"/*a\n*/b/**/":             {"/*a\n*/", "/**/"},
		"\"//\" + \"/*\" // \"c\"": {"// \"c\""},
		"/*//*/ a // /*":           {"/*//*/", "// /*"},
		"a // b\n/* c":             {"// b"},
		"a // b\n\" c // d":        {"// b"},
	} {
		if got := Comments(src); !slices.Equal(got, want) {
			t.Errorf("%q: got %q, want %q", src, got, want)
		}
	}
}

// TestParseExpr checks that a text such as that of --invariant is one expression, and nothing else.
func TestParseExpr(t *testing.T) {
	for _, text := range []string{"n > 1", " n > 1 // more\n", "{ val a = 1 a }", "(1, 2)", "f(x)", "all { a, b }"} {
		if _, err := ParseExpr("e", text); err != nil {
			t.Errorf("%q: %v", text, err)
		}
	}
	for _, text := range []string{"", "n > 1 m", "n > 1)", "n > 1, m", "n > 1 }", "n > 1; m", "1 2", "a b", "a = ", "val a = 1", "n > 1 or", "module m {}", "/// doc"} {
		if e, err := ParseExpr("e", text); err == nil {
			t.Errorf("%q gives %v", text, e)
		}
	}
}

// A parameter without an annotation has a nil *Type.
func TestStringOfNoType(t *testing.T) {
	// Not through fmt, which would hide a fault.
	if got := (Param{}).Type.String(); got != "<nil>" {
		t.Errorf("got %q", got)
	}
}
