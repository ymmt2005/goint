package syntax

import (
	"fmt"
	"strings"
	"testing"
)

// TestPlaceOfMistake checks that a mistake in a definition is not reported before the place where it is, wherever the definition is. A definition inside an
// expression has several readings: it can end early, and have no body at all.
func TestPlaceOfMistake(t *testing.T) {
	heads := []string{"def f(k) = ", "pure def f(k: int): int = ", "def f(k, l) = ", "action f(k) = ", "val f = ", "def f = ", "nondet f = ", "def f(k): int = "}
	bodies := []string{
		"k + 1", "k + (l * 2)", "{ val a = k + 1 if (a > 3) a else 0 }", "if (k > 3) k else l", "all { x < k, x' = x + k }", "[k, 1]", "(k, l)", "f(k, 1)",
		"{ a: k, b: 1 }", "k.map(j => j + 1)", "{ def g(j) = j + 1 g(k) }", "match k { A(n) => n | B => 1 }", "and { k, l }", "Set(k).exists(j => { val m = j m > 1 })",
	}
	arounds := []string{
		"module m { val y = { %s f(1) } }",
		"module m { val y = { %s { f(1) } } }",
		"module m { action y = all { x < 3, { %s x' = f(1) } } }",
		"module m { val y = { val z = 1 %s z } }",
		"module m { val y = { def g(a) = a + 1 { def h(b) = { %s f(b) } h(g(1)) } } }",
	}
	// places returns the offsets of the mistakes from the start of the definition.
	places := func(around, def string) ([]int, string) {
		text := fmt.Sprintf(around, def)
		start := strings.Index(around, "%s")
		_, err := Parse("m.qnt", text)
		var places []int
		if errs, ok := err.(Errors); ok {
			for _, e := range errs {
				places = append(places, e.Pos.Offset-start)
			}
		}
		return places, text
	}
	found := 0
	for _, head := range heads {
		for _, body := range bodies {
			for i := range len(body) + 1 {
				if i > 0 && i < len(body) && body[i] != ' ' && body[i-1] != ' ' {
					continue
				}
				for _, bad := range []string{" * ", " else ", " ) ", " ] ", " = ", " ; ; ", " , "} {
					def := head + body[:i] + bad + body[i:] + " "
					if top, _ := places("module m { %s val o = 1 }", def); len(top) != 1 {
						continue
					}
					found++
					for _, around := range arounds {
						// With * at the end, f and (1) after it can be two expressions, which is correct.
						if got, text := places(around, def); len(got) > 1 || len(got) == 1 && got[0] < len(head)+i {
							t.Errorf("got %v, want one place from %d on: %s", got, len(head)+i, text)
						}
					}
				}
			}
		}
	}
	if found < 1000 {
		t.Errorf("only %d mistakes", found)
	}
}
