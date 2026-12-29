package temporal_test

import (
	"maps"
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
)

// TestSet compares sets of one to three words with maps.
func TestSet(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 1))
	for range 2000 {
		size := 1 + r.IntN(3*64)
		random := func() (temporal.Set, map[int]bool) {
			set, all := temporal.NewSet(size), map[int]bool{}
			for range r.IntN(5) {
				i := r.IntN(size)
				set.Add(i)
				all[i] = true
			}
			if len(all) == 0 && r.IntN(2) == 0 {
				return nil, all
			}
			return set, all
		}
		other, otherAll := random()
		one := r.IntN(size)
		for name, c := range map[string]struct {
			set func(s temporal.Set)
			all func(m map[int]bool)
		}{
			"Add":       {func(s temporal.Set) { s.Add(one) }, func(m map[int]bool) { m[one] = true }},
			"Remove":    {func(s temporal.Set) { s.Remove(one) }, func(m map[int]bool) { delete(m, one) }},
			"AddAll":    {func(s temporal.Set) { s.AddAll(other) }, func(m map[int]bool) { maps.Copy(m, otherAll) }},
			"RemoveAll": {func(s temporal.Set) { s.RemoveAll(other) }, func(m map[int]bool) { maps.DeleteFunc(m, func(i int, _ bool) bool { return otherAll[i] }) }},
		} {
			set, all := random()
			if set == nil {
				set = temporal.NewSet(size)
			}
			before, meets := slices.Clone(other), false
			for i := range all {
				meets = meets || otherAll[i]
			}
			if set.Meets(other) != meets {
				t.Fatalf("%v meets %v: %v", all, otherAll, !meets)
			}
			c.set(set)
			c.all(all)
			for i := range size {
				if set.Has(i) != all[i] {
					t.Fatalf("%s: %d is in the set: %v", name, i, set.Has(i))
				}
			}
			if set.IsEmpty() != (len(all) == 0) {
				t.Fatalf("%s: the set %v is empty: %v", name, all, set.IsEmpty())
			}
			if !slices.Equal(other, before) {
				t.Fatalf("%s changes the other set", name)
			}
		}
	}
}
