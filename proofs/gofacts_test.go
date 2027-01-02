// Package proofs has no Go code. Its test asks Go about the facts about Go in Goint/Model/Examples.lean.
package proofs

import (
	"fmt"
	"math"
	"slices"
	"testing"
)

type (
	phase    interface{ isPhase() }
	approved struct{ User int }
	redeemed struct{ User int }
)

func (approved) isPhase() {}
func (redeemed) isPhase() {}

func (a approved) user() int { return a.User }

type state struct{ N int }

func (s *state) get() int { return s.N }

func narrow(n int) (int, approved) { return n, approved{n} }

func wide(n int) (int, phase) { return narrow(n) }

func never(func() int) int { return 0 }

func swap(a, b int) (int, int) { return b, a }

func half(n, by int) (int, int) { return n, n / by }

func twice(n int, f func(int) int) int { return f(f(n)) }

func user(from phase) int {
	v, ok := from.(approved)
	if ok {
		return v.User
	}
	return v.User - 1
}

func sign(from phase) (x int) {
	switch v := from.(type) {
	case approved:
		x = v.User
	case redeemed:
		x = -v.User
	}
	return x
}

func notRedeemed(from phase) (x phase) {
	switch v := from.(type) {
	default:
		x = v
	case redeemed:
		x = nil
	}
	return x
}

// TestGoFacts has the facts about Go as in Examples.lean, which says the same about the definition of models. A new fact belongs in both.
func TestGoFacts(t *testing.T) {
	type inner struct{ F, E int }
	type outer struct{ G inner }
	zero, one, seven := 0, 1, 7
	const mistake = "mistake"
	for _, c := range []struct {
		name string
		x    func() any
		want string
	}{
		{"x, x = 1, 2", func() any { var x int; x, x = 1, 2; return x }, "2"},
		{"a, x = x, a", func() any { a, x := 1, 2; a, x = x, a; _ = a; return x }, "1"},
		{"x, y = swap(x, y)", func() any { x, y := 1, 2; x, y = swap(x, y); return []int{x, y} }, "[2 1]"},
		{"x, x = swap(1, 2)", func() any { var x int; x, x = swap(1, 2); return x }, "1"},
		{"x, _ := half(7, zero)", func() any { x, _ := half(seven, zero); return x }, mistake},
		{"a := x; a.F = 2", func() any { x := inner{F: 1}; a := x; a.F = 2; _ = a; return x.F }, "1"},
		{"x.G.F = 2", func() any { x := outer{inner{1, 3}}; x.G.F = 2; return x }, "{{2 3}}"},
		{"division and remainder", func() any { return []int{-seven / 2, -seven % 2, seven / -2, seven % -2} }, "[-3 -1 -3 1]"},
		{"min and max", func() any { return []int{min(seven, -2), max(seven, -2)} }, "[-2 7]"},
		{"the order of strings", func() any { return slices.IsSorted([]string{"", "B", "a", "ab", "b", "z", "é", "日"}) }, "true"},
		{"v, ok := x.(approved) for approved, redeemed and nil", func() any { return []int{user(approved{5}), user(redeemed{5}), user(nil)} }, "[5 -1 -1]"},
		{"two cases with the same data", func() any {
			return []bool{phase(approved{5}) == approved{5}, phase(approved{5}) == phase(redeemed{5}), phase(approved{0}) == nil}
		}, "[true false false]"},
		{"a type switch", func() any { return []int{sign(approved{5}), sign(redeemed{5})} }, "[5 -5]"},
		{"a function reads a variable when it is called", func() any { n := one; f := func(a int) int { return a + n }; n = 5; return f(2) }, "7"},
		{"a function as an argument", func() any { n := 5; return twice(2, func(a int) int { return a + n }) }, "12"},
		{"a method as a function", func() any { v := approved{1}; f := v.user; v.User = 2; _ = v; return f() }, "1"},
		{"a method of the state as a function", func() any { s := &state{1}; f := s.get; s.N = 5; return f() }, "5"},
		{"return f(x) with a case for an interface", func() any { _, x := wide(5); return x == phase(approved{5}) }, "true"},
		{"two active calls of a function", func() any {
			p := func(g func(h func(int) int) int, n int) int { x := n; return g(func(y int) int { return x + y }) }
			return p(func(h func(int) int) int { return p(func(k func(int) int) int { return h(10)*1000 + k(100) }, 2) }, one)
		}, "11102"},
		{"a method of nothing as an argument", func() any { var none []approved; return never(none[zero].user) }, mistake},
		{"the variable of a type switch in default", func() any {
			return []bool{notRedeemed(approved{5}) == approved{5}, notRedeemed(redeemed{5}) == nil, notRedeemed(nil) == nil}
		}, "[true true true]"},
		{"case nil", func() any {
			var p phase
			switch p.(type) {
			case nil:
				return 1
			default:
				return 2
			}
		}, "1"},
		{"unused division by zero", func() any { n := seven / zero; n = 0; return n }, mistake},
		{"switch 7 / zero without a case", func() any {
			switch seven / zero {
			default:
			}
			return nil
		}, mistake},
		{"zero != 0 && 7/zero > 0", func() any { return zero != 0 && seven/zero > 0 }, "false"},
		{"for range -3", func() any {
			x := 0
			for range -3 * one {
				x = 1
			}
			return x
		}, "0"},
		{"for i := range n that changes n and i", func() any {
			x, n := 0, 3
			for i := range n {
				n = 9
				i += 5
				x += i
			}
			return x
		}, "18"},
		{"the smallest number % -1", func() any { return math.MinInt64 % -int64(one) }, "0"},
		// From here, Go goes on. For a model, these are mistakes.
		{"a type switch without nil", func() any { return sign(nil) }, "0"},
		{"the largest number + 1", func() any { return math.MaxInt64 + int64(one) }, fmt.Sprint(math.MinInt64)},
		{"the smallest number / -1", func() any { return math.MinInt64 / -int64(one) }, fmt.Sprint(math.MinInt64)},
	} {
		got := func() (s string) {
			defer func() {
				if recover() != nil {
					s = mistake
				}
			}()
			return fmt.Sprint(c.x())
		}()
		if got != c.want {
			t.Errorf("%s: got %s, want %s", c.name, got, c.want)
		}
	}
}
