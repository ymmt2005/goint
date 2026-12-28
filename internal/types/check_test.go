package types

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// check returns the mistakes in a spec without the name of the file.
func check(t *testing.T, source string) (*resolve.Program, *Info, []string) {
	t.Helper()
	path := filepath.Join(t.TempDir(), "x.qnt")
	if err := os.WriteFile(path, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	p, err := resolve.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	info, err := Check(p)
	if err == nil {
		return p, info, nil
	}
	var errs syntax.Errors
	if !errors.As(err, &errs) {
		t.Fatal(err)
	}
	var out []string
	for _, e := range errs {
		if e.Code != "QNT000" {
			t.Errorf("the code is %s", e.Code)
		}
		line := strings.TrimPrefix(e.Error(), path+":")
		out = append(out, strings.NewReplacer("[QNT000] ", "", path+":", "").Replace(line))
	}
	return p, nil, out
}

// TestMessages checks the texts and the places of mistakes. The suite in package conformance checks which
// specs have some.
func TestMessages(t *testing.T) {
	// The module starts in line 1, and these in line 2.
	for _, c := range []struct{ name, source, want string }{
		{"argument", `val t = 1 + "s"`,
			`2:13: this has the type str, but argument 2 of + must have the type int`},
		{"next value", "var x: int\naction init = x' = \"s\"",
			`3:20: this has the type str, but the next value of x must have the type int`},
		{"condition", `val t = if (1) 1 else 2`,
			`2:13: this has the type int, but the condition of if must have the type bool`},
		{"else", `val t = if (true) 1 else "s"`,
			`2:26: this has the type str, but the else branch must have the type int`},
		{"annotation", `pure def f(x: int): str = x`,
			`2:27: this has the type int, but the result of f must have the type str`},
		{"annotation of a value", `val t: str = 1`,
			`2:14: this has the type int, but t must have the type str`},
		{"any type", `pure def f(x: a): a = x + 1`,
			`2:23: this has the type a, but argument 1 of + must have the type int: a stands for any type, not for int`},
		{"names of variables", `pure def f(x: a): bool = x == (y => y)`,
			`2:32: this has the type (b) => b, but argument 2 of == must have the type a: a stands for any type, not for (b) => b`},
		{"two types with one name", "val z = 1\n}\nmodule b {\ntype T\nconst c: T\n}\nmodule c {\ntype T\nimport b.c\nconst d: T\nval t = c == d",
			`12:14: this has the type T, but argument 2 of == must have the type T: the type T of 9:1 is not that of 5:1`},
		{"a wrong type used twice", "type P[a] = Set[a]\ntype Q = List[P]\nconst c: Q\nconst d: Q",
			`3:15: the type P has 1 parameter, not 0`},
		{"a wrong generic type used in many places", "type P[a] = Set[a]\ntype O[a] = Some(a) | Many(P) | None\ntype M = A(O[int]) | B(O[str])\nval t = Set(Some(1), None)",
			`3:28: the type P has 1 parameter, not 0`},
		{"an annotation for a constant", "const c: Set[p]\npure def f(x: a): int = if (c.contains(x)) x + 1 else 0\nval t = c.map(i => i + 1)",
			`3:44: this has the type a, but argument 1 of + must have the type int: a stands for any type, not for int`},
		{"two mistakes in the order of the source", "val u = t + true\nval t = 1 + \"s\"",
			"2:13: this has the type bool, but argument 2 of + must have the type int\n3:13: this has the type str, but argument 2 of + must have the type int"},
		{"inside a lambda", `val t = Set("s").map(x => x + 1)`,
			`2:27: this has the type str, but argument 1 of + must have the type int`},
		{"result of a lambda", `val t = Set(1).filter(x => x + 1)`,
			`2:28: this has the type int, but the result of argument 2 of filter must have the type bool`},
		{"parameters of a lambda", `val t = Set((1, 2)).map((a, b) => a)`,
			`2:25: this has the type (a, b) => a, but argument 2 of map must have the type ((int, int)) => c: the operator has 2 parameters, not 1`},
		{"number of arguments", "pure def f(x, y) = x + y\nval t = f(1)",
			`3:9: f takes 2 arguments, not 1`},
		{"no operator", "val f = 1\nval t = f(1)",
			`3:9: f has the type int, so it takes no arguments`},
		{"part of itself", `pure def f(x) = x(x)`,
			`2:17: x cannot have the type (a) => b: a would be a part of itself`},
		{"no built-in value", `val t = List(1, 2).foldl(0, Tup)`,
			`2:29: the operator Tup cannot stand here`},
		{"missing field", `val t = { a: 1 }.b`,
			`2:9: { a: int } has no field b`},
		{"missing item", `val t = (1, 2)._3`,
			`2:9: (int, int) has no item 3`},
		{"no record", `val t = 1.a`,
			`2:9: this has the type int, which is not a record`},
		{"unknown field", "pure def f(r: { a: int }): int = r.a\nval t = f({ a: 1, b: 2 })",
			`3:11: this has the type { a: int, b: int }, but argument 1 of f must have the type { a: int }: field b is not in { a: int }`},
		{"wrong field", "pure def f(r: { a: int }): int = r.a\nval t = f({ a: \"s\" })",
			`3:11: this has the type { a: str }, but argument 1 of f must have the type { a: int }: in field a, str is not int`},
		{"updated field", `val t = { a: 1 }.with("a", "s")`,
			`2:28: this has the type str, but the field a must have the type int`},
		{"names of types", "type K = int\ntype P[a, b] = (a, b)\npure def f(x: P[K, Set[str]]): K = x._1\nval t = f(1)",
			`5:11: this has the type int, but argument 1 of f must have the type P[K, Set[str]]`},
		{"arguments of a type", "type P[a] = Set[a]\npure def f(x: P): int = 1",
			`3:15: the type P has 1 parameter, not 0`},
		{"sum type", "type A = X(int) | Y\ntype B = V | W\nval t = X(1) == V",
			`4:17: this has the type B, but argument 2 of == must have the type A: variant X is missing in B`},
		{"no case", "type A = X(int) | Y\nval t = match X(1) { | X(i) => i }",
			`3:9: there is no case for the variant Y`},
		{"unknown case", "type A = X(int) | Y\nval t = match Y { | X(i) => i | Q => 0 | _ => 1 }",
			`3:33: A has no variant Q`},
		{"last case", "type A = X(int) | Y\nval t = match Y { | _ => 0 | X(i) => i }",
			`3:30: the case _ must be the last one`},
		{"result of a case", "type A = X(int) | Y\nval t = match Y { | X(i) => i | Y => \"s\" }",
			`3:38: this has the type str, but the result of the case Y must have the type int`},
		{"each definition once", "val u = t + 1\nval t = 1 + \"s\"\nval v = 1 + true + \"s\"",
			"3:13: this has the type str, but argument 2 of + must have the type int\n4:13: this has the type bool, but argument 2 of + must have the type int"},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, _, got := check(t, "module x {\n"+c.source+"\n}")
			if got := strings.Join(got, "\n"); got != c.want {
				t.Errorf("got  %s\nwant %s", got, c.want)
			}
		})
	}
}

// TestConditions checks expressions that do not stand in a file.
func TestConditions(t *testing.T) {
	p, _, _ := check(t, "module x {\nvar n: int\ntype A = X(int) | Y\nval bad = 1\n}")
	m, err := p.Main("")
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct{ expr, want string }{
		{"n == 1", ""},
		{"{ pure def f(y) = y\n f(n) == 1 and f(true) }", ""},
		{`n == "s"`, `<expression "n == \"s\"">:1:6: [QNT000] this has the type str, but argument 2 of == must have the type int`},
		{"bad", `<expression "bad">:1:1: [QNT000] this has the type int, but a condition must have the type bool`},
		{`variant("Q", 1) == Y`, `<expression "variant(\"Q\", 1) == Y">:1:20: [QNT000] this has the type A, but argument 2 of == must have the type Q(int) | ...: variant Q is missing in A`},
		{`variant("Q", 1) == variant("Q", 2)`, `<expression "variant(\"Q\", 1) == variant(\"Q\", 2)">:1:1: [QNT000] no type has the variants of Q(int) | ...`},
	} {
		q, err := p.With(m, nil, []string{"n == 0", c.expr}, nil)
		if err != nil {
			t.Fatal(err)
		}
		info, err := Check(q)
		got := ""
		if err != nil {
			got = err.Error()
		} else if info.Exprs[q.Conditions[1].Expr] == nil {
			t.Errorf("%s: no type", c.expr)
		}
		if got != c.want {
			t.Errorf("%s\ngot  %s\nwant %s", c.expr, got, c.want)
		}
	}
}
