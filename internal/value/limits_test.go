package value

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"testing"
)

// setGen makes a random set. The set is made again for each limit, since a limit can already
// matter there. elem makes a random value that may be an element.
type setGen struct {
	set  func() Set
	elem func() Value
}

func randomInts(r *rand.Rand) func() Set {
	a, n := r.IntN(6)-2, r.IntN(5)
	switch r.IntN(3) {
	case 0:
		return func() Set { return Interval(Int(a), Int(a+n-1)) }
	case 1:
		var vs []int
		for range n {
			vs = append(vs, r.IntN(8)-2)
		}
		return func() Set { return NewSet(ints(vs...)...) }
	default:
		x, y := randomInts(r), randomInts(r)
		return func() Set { return Union(x(), y()) }
	}
}

// randomSet returns a set of one of four types.
func randomSet(r *rand.Rand, kind int) setGen {
	x, y, z := randomInts(r), randomInts(r), randomInts(r)
	pick := func(s func() Set) func() Value {
		at := r.IntN(1000)
		return func() Value {
			vs := s().Finite().Elems()
			if len(vs) == 0 {
				return Int(0)
			}
			return vs[at%len(vs)]
		}
	}
	listed := r.IntN(3) == 0
	switch kind {
	case 0:
		return setGen{x, func() Value { return Int(r.IntN(8) - 2) }}
	case 1:
		if listed {
			return setGen{func() Set { return NewSet(x(), y(), z()) }, func() Value { return y() }}
		}
		return setGen{func() Set { return Powerset(x()) }, func() Value { return y() }}
	case 2:
		a, b := pick(y), pick(z)
		elem := func() Value { return NewTuple(a(), b()) }
		if listed {
			return setGen{func() Set { return NewSet(elem(), NewTuple(b(), a())) }, elem}
		}
		return setGen{func() Set { return Product(x(), y()) }, elem}
	default:
		a, b := pick(y), pick(z)
		elem := func() Value { return NewMap([]Value{a()}, []Value{b()}) }
		if listed {
			return setGen{func() Set { return NewSet(elem()) }, elem}
		}
		return setGen{func() Set { return Maps(Intersect(x(), y()), z()) }, elem}
	}
}

// try returns the result of f as text, or limited for the error that something is too large.
func try(t *testing.T, f func() any) (result string, limited bool) {
	defer func() {
		if e := recover(); e != nil {
			err, _ := e.(error)
			if v := (*Error)(nil); !errors.As(err, &v) || v.Code != "QNT501" {
				panic(e)
			}
			limited = true
		}
	}()
	return fmt.Sprint(f()), false
}

// TestLimitsKeepResults checks the rule for all limits: one may refuse an operation, but
// never change its result. The real limits are too large for a test to reach.
func TestLimitsKeepResults(t *testing.T) {
	operations := map[string]func(a, b setGen) any{
		"has":         func(a, _ setGen) any { return a.set().Has(a.elem()) },
		"has set":     func(a, b setGen) any { return NewSet(a.set()).Has(b.set()) },
		"has itself":  func(a, _ setGen) any { return NewSet(a.set()).Has(a.set()) },
		"in powerset": func(a, b setGen) any { return Powerset(a.set()).Has(b.set()) },
		"subset":      func(a, b setGen) any { return Subset(a.set(), b.set()) },
		"subset sets": func(a, b setGen) any { return Subset(NewSet(a.set()), NewSet(b.set(), a.set())) },
		"equal":       func(a, b setGen) any { return Equal(a.set(), b.set()) },
		"compare":     func(a, b setGen) any { return Compare(a.set(), b.set()) },
		"union":       func(a, b setGen) any { return Union(a.set(), b.set()) },
		"intersect":   func(a, b setGen) any { return Intersect(a.set(), b.set()) },
		"exclude":     func(a, b setGen) any { return Exclude(a.set(), b.set()) },
		"flatten":     func(a, b setGen) any { return Flatten(NewSet(a.set(), b.set())) },
		"size":        func(a, _ setGen) any { return a.set().Size() },
		"finite":      func(a, _ setGen) any { return a.set().Finite() },
		"hash":        func(a, _ setGen) any { return a.set().Hash() },
		"tuple":       func(a, b setGen) any { return NewTuple(a.set(), b.set()) },
	}
	refused, answered := map[string]int{}, map[string]int{}
	for seed := range uint64(1500) {
		// The generators keep r for elements, so each run gets the same numbers again.
		run := func(op func(a, b setGen) any) (string, bool) {
			r := rand.New(rand.NewPCG(seed, 1))
			kind := r.IntN(4)
			return try(t, func() any { return op(randomSet(r, kind), randomSet(r, kind)) })
		}
		for name, op := range operations {
			// The reference lists each set first, so that no description matters.
			want, limited := run(func(a, b setGen) any {
				l := func(g setGen) setGen { return setGen{func() Set { return g.set().Finite() }, g.elem} }
				return op(l(a), l(b))
			})
			if limited {
				t.Fatalf("%s with seed %d is too large for the reference", name, seed)
			}
			for _, limits := range [][2]int{{1 << 24, 1 << 12}, {1 << 24, 0}, {1 << 24, 3}, {1, 0}, {2, 0}, {3, 2}, {5, 1}, {8, 8}, {20, 4}} {
				undo := SetLimits(limits[0], limits[1])
				got, limited := run(op)
				undo()
				if limited {
					refused[name]++
				} else if answered[name]++; got != want {
					t.Errorf("%s with seed %d and the limits %v: %s, want %s", name, seed, limits, got, want)
				}
			}
		}
	}
	for name := range operations {
		if answered[name] == 0 || refused[name] == 0 {
			t.Errorf("%s: %d answers, and %d are refused, so this tests nothing", name, answered[name], refused[name])
		}
	}
}

// TestPrintLargeSets checks that a set of any size has a text, since a trace can show it.
func TestPrintLargeSets(t *testing.T) {
	big := Interval(Int(1), Int(1<<40))
	for _, c := range []struct {
		set  Set
		want string
	}{
		{Integers, "Int"},
		{big, "1.to(1099511627776)"},
		{Powerset(Interval(Int(1), Int(3))), "Set(1, 2, 3).powerset()"},
		{Product(NewSet(Int(1)), NewSet(Int(2), Int(3))), "Set((1, 2), (1, 3))"},
		{Product(Integers, NewSet()), "Set()"},
		{Product(Integers, NewSet(Int(2))), "tuples(Int, Set(2))"},
		{Product(big, Product(big, Naturals)), "tuples(1.to(1099511627776), tuples(1.to(1099511627776), Nat))"},
		{Maps(NewSet(Int(1)), Product(big, big)), "Set(1).setOfMaps(tuples(1.to(1099511627776), 1.to(1099511627776)))"},
	} {
		if got := c.set.String(); got != c.want {
			t.Errorf("got %s, want %s", got, c.want)
		}
	}
}
