package value

import (
	"math"
	"math/big"
	"math/rand/v2"
	"testing"
)

// TestChoice checks that a choice gives each element of a small set once, whatever the first one is, and that the first one can be any.
func TestChoice(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	most := 100_000
	ints := func(a, b int) Set { return Interval(Int(a), Int(b)) }
	for name, c := range map[string]struct {
		set Set
		// all is the number of elements if a choice tries them all, or else 0.
		all int
	}{
		"listed":                  {NewSet(Int(3), Int(5), Int(9)), 3},
		"one":                     {NewSet(Int(3)), 1},
		"interval":                {ints(-2, 96), 99},
		"large interval":          {ints(1, 100), 0},
		"negative":                {ints(-5, -3), 3},
		"tuples":                  {Product(ints(1, 50), ints(1, 50)), 2500},
		"nested":                  {Product(Product(ints(1, 2), ints(1, 3)), ints(1, 2)), 12},
		"half large":              {Product(ints(1, 3), ints(1, 100)), 0},
		"powerset":                {Powerset(ints(1, 6)), 64},
		"large powerset":          {Powerset(ints(1, 7)), 0},
		"huge powerset":           {Powerset(ints(1, 200)), 0},
		"maps":                    {Maps(ints(1, 3), ints(1, 4)), 64},
		"maps to nothing":         {Maps(ints(2, 1), ints(1, 4)), 1},
		"maps to maps":            {Maps(ints(1, 2), Maps(ints(1, 2), ints(1, 2))), 16},
		"maps to many maps":       {Maps(ints(1, 2), Maps(ints(1, 5), ints(1, 3))), 0},
		"maps to 81 maps":         {Maps(ints(1, 1), Maps(ints(1, 4), ints(1, 3))), 81},
		"maps to many tuples":     {Maps(ints(1, 2), Product(ints(1, 10), ints(1, 10))), 0},
		"maps to 99 tuples":       {Maps(ints(1, 1), Product(ints(1, 9), ints(1, 11))), 99},
		"maps to large powersets": {Maps(ints(1, 2), Powerset(ints(1, 7))), 0},
		"tuples of many maps":     {Product(ints(1, 2), Maps(ints(1, 5), ints(1, 3))), 0},
		"tuples of many tuples":   {Product(ints(1, 2), Product(ints(1, 10), ints(1, 10))), 0},
		"no maps to many maps":    {Maps(ints(2, 1), Maps(ints(1, 5), ints(1, 3))), 1},
		"tuples of no maps":       {Product(Maps(ints(2, 1), ints(1, 200)), ints(1, 20)), 20},
		"no maps to integers":     {Product(ints(1, 20), Maps(ints(2, 1), Integers)), 20},
		"many maps":               {Maps(ints(1, 40), ints(1, 2)), -1},
		"all integers":            {Integers, 0},
		"natural numbers":         {Naturals, 0},
		"maps to integers":        {Maps(ints(1, 2), Integers), 0},
	} {
		firsts := map[string]bool{}
		for i := range 300 {
			if i > 0 {
				most = 100
			}
			seen := map[string]bool{}
			choice := NewChoice(c.set, r.Uint64)
			n := 0
			for v, ok := choice.Next(); ok; v, ok = choice.Next() {
				if n == 0 {
					firsts[v.String()] = true
				}
				if n++; c.all < 0 && n > most {
					break
				}
				if !c.set.Has(v) {
					t.Fatalf("%s: %v is not in the set", name, v)
				}
				seen[v.String()] = true
			}
			switch {
			case c.all < 0:
				if n <= most {
					t.Fatalf("%s: only %d tries", name, n)
				}
			case n != max(1, c.all) || len(seen) != n:
				t.Fatalf("%s: got %d elements, %d different ones, want %d", name, n, len(seen), max(1, c.all))
			}
		}
		if want := min(100, c.all); c.all > 0 && len(firsts) < want*9/10 || c.all <= 0 && len(firsts) < 80 {
			t.Errorf("%s: only %d different first elements", name, len(firsts))
		}
	}
}

// described makes a random set that is not empty. It returns how many elements the set has, and whether a choice gives all of them, by the rule in the comment of Choice.
func described(r *rand.Rand, depth int) (s Set, size float64, all bool) {
	kind := r.IntN(6)
	if depth == 0 {
		kind = r.IntN(3)
	}
	// Sizes around the limit matter most.
	n := []int{1, 2, 3, 5, 9, 10, 11, 99, 100, 101}[r.IntN(10)]
	switch kind {
	case 0:
		return Interval(Int(-3), Int(n-4)), float64(n), n < 100
	case 1:
		var elems []Value
		for i := range n {
			elems = append(elems, Int(i*i))
		}
		return NewSet(elems...), float64(n), n < 100
	case 2:
		return []Set{Integers, Naturals}[r.IntN(2)], math.Inf(1), false
	case 3:
		n = r.IntN(9)
		return Powerset(Interval(Int(1), Int(n))), math.Pow(2, float64(n)), n < 7
	case 4:
		size, all = 1, true
		var parts []Set
		for range 2 + r.IntN(2) {
			p, n, _ := described(r, depth-1)
			parts, size, all = append(parts, p), size*n, all && n < 100
		}
		return Product(parts...), size, all
	}
	keys := r.IntN(4)
	to, values, _ := described(r, depth-1)
	return Maps(Interval(Int(1), Int(keys)), to), math.Pow(values, float64(keys)), keys == 0 || values < 100
}

// TestChoiceRule checks random sets against the rule.
func TestChoiceRule(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	complete, single := 0, 0
	for range 4000 {
		s, size, all := described(r, 3)
		seen := map[string]bool{}
		n := 0
		const most = 3000
		c := NewChoice(s, r.Uint64)
		for v, ok := c.Next(); ok && n < most; v, ok = c.Next() {
			if n++; !s.Has(v) {
				t.Fatalf("%v is not in %v", v, s)
			}
			seen[v.String()] = true
		}
		if len(seen) != n {
			t.Fatalf("%v: %d elements, but only %d different ones", s, n, len(seen))
		}
		switch {
		case !all:
			if single++; n != 1 {
				t.Fatalf("%v: %d elements, want one", s, n)
			}
		case n < most:
			if complete++; float64(n) != size {
				t.Fatalf("%v: %d elements, want all %v", s, n, size)
			}
		case size < most:
			t.Fatalf("%v: more than its %v elements", s, size)
		}
	}
	if complete < 500 || single < 500 {
		t.Errorf("%d sets gave all elements, and %d gave one", complete, single)
	}
}

// TestChoiceIsEven checks that every element is as likely as the others.
func TestChoiceIsEven(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	for _, s := range []Set{Interval(Int(1), Int(7)), Powerset(Interval(Int(1), Int(3))), Maps(Interval(Int(1), Int(2)), NewSet(Int(1), Int(5), Int(6))),
		Maps(Interval(Int(1), Int(2)), Maps(Interval(Int(1), Int(2)), Interval(Int(1), Int(2)))), Product(Interval(Int(1), Int(2)), Powerset(Interval(Int(1), Int(2)))),
	} {
		const each = 2000
		n := int(s.Size().(Int))
		counts := map[string]int{}
		for range each * n {
			v, _ := NewChoice(s, r.Uint64).Next()
			counts[v.String()]++
		}
		for v, got := range counts {
			if len(counts) != n || got < each*8/10 || got > each*12/10 {
				t.Errorf("%v: %s came %d times, want about %d", s, v, got, each)
			}
		}
	}
}

// TestHugeChoice checks sets whose size does not divide the 2^64 numbers of the generator, and those without an end.
func TestHugeChoice(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	const each = 3000
	pick := func(s Set) *big.Int {
		v, _ := NewChoice(s, r.Uint64).Next()
		if i, ok := v.(Int); ok {
			return big.NewInt(int64(i))
		}
		x, ok := new(big.Int).SetString(v.String(), 10)
		if !ok {
			t.Fatalf("%v is no number", v)
		}
		return x
	}
	// The rest of a division would give the first quarter of 2^64 numbers twice, which is a third of this set.
	first, thirds := -1<<62, [3]int{}
	for range 3 * each {
		thirds[new(big.Int).Rsh(new(big.Int).Sub(pick(Interval(Int(first), Int(1<<63-1))), big.NewInt(int64(first))), 62).Int64()]++
	}
	for _, n := range thirds {
		if n < each*9/10 || n > each*11/10 {
			t.Errorf("the thirds of a huge interval came %v times", thirds)
		}
	}
	negative, small := 0, 0
	for range 2 * each {
		if pick(Integers).Sign() < 0 {
			negative++
		}
		n := pick(Naturals)
		if n.Sign() < 0 {
			t.Fatalf("the natural number %v is negative", n)
		}
		if n.BitLen() <= 254 {
			small++
		}
	}
	if negative < each*9/10 || negative > each*11/10 || small < each*9/10 || small > each*11/10 {
		t.Errorf("of %d integers, %d are negative, and of the natural numbers, %d are in the lower half", 2*each, negative, small)
	}
}
