// Package proofs has no Go code. Its test asks Go about the facts in Goint/Model/Examples.lean.
package proofs

import (
	"fmt"
	"math"
	"testing"
)

// TestGoFacts has the facts about Go as in Examples.lean, which says the same about the definition of models. A new fact belongs in both.
func TestGoFacts(t *testing.T) {
	type holder struct{ M map[int]int }
	zero, one, seven := 0, 1, 7
	const mistake = "mistake"
	for _, c := range []struct {
		name string
		x    func() any
		want string
	}{
		{"i, x[i] = 1, 5", func() any { i, x := 0, map[int]int{}; i, x[i] = 1, 5; _ = i; return x }, "map[0:5]"},
		{"x, x = 1, 2", func() any { var x int; x, x = 1, 2; return x }, "2"},
		{"a, x = x, a", func() any { a, x := 1, 2; a, x = x, a; _ = a; return x }, "1"},
		{"write to a nil map", func() any { var x map[int]int; x[1] = 1; return x }, mistake},
		{"x[1]++ without the key", func() any { x := map[int]int{}; x[1]++; return x }, "map[1:1]"},
		{"read from a nil map", func() any { var x map[int]int; return x[1] }, "0"},
		{"delete from a nil map", func() any { var x map[int]int; delete(x, 1); return x == nil }, "true"},
		{"x[1][2] = 3 without x[1]", func() any { x := map[int]map[int]int{}; x[1][2] = 3; return x }, mistake},
		{"x[1].M[2] = 3 without x[1]", func() any { x := map[int]holder{}; x[1].M[2] = 3; return x }, mistake},
		{"x[1].M[2] = 3", func() any { x := map[int]holder{1: {map[int]int{}}}; x[1].M[2] = 3; return x }, "map[1:{map[2:3]}]"},
		{"delete(x[1], 2) without x[1]", func() any { x := map[int]map[int]int{}; delete(x[1], 2); return x }, "map[]"},
		{"division and remainder", func() any { return []int{-seven / 2, -seven % 2, seven / -2, seven % -2} }, "[-3 -1 -3 1]"},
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
		// Go goes on in these three. For a model, they are mistakes.
		{"a key that is twice in a literal", func() any { return map[int]int{one: 10, 1: 20} }, "map[1:10]"},
		{"the largest number + 1", func() any { return math.MaxInt64 + int64(one) }, fmt.Sprint(math.MinInt64)},
		{"the smallest number / -1", func() any { return math.MinInt64 / -int64(one) }, fmt.Sprint(math.MinInt64)},
		{"the smallest number % -1", func() any { return math.MinInt64 % -int64(one) }, "0"},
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
