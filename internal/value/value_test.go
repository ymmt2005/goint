package value

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"testing"
)

func ints(is ...int) []Value {
	var vs []Value
	for _, i := range is {
		vs = append(vs, Int(i))
	}
	return vs
}

// record returns a record from names and integers in turn.
func record(fields ...any) Value {
	var names []string
	var vals []Value
	for i := 0; i < len(fields); i += 2 {
		names, vals = append(names, fields[i].(string)), append(vals, Int(fields[i+1].(int)))
	}
	return NewRecord(ShapeOf(names...), vals)
}

// samples returns different values of every kind.
func samples() []Value {
	big1 := Add(Int(math.MaxInt64), Int(1))
	return []Value{
		Bool(false), Bool(true),
		Int(-1), Int(0), Int(1), Int(math.MaxInt64), Int(math.MinInt64), big1, Sub(Neg(big1), Int(1)), Mul(big1, Int(4)), Neg(Mul(big1, Int(4))),
		NewStr(""), NewStr("a"), NewStr("b"),
		Unit, NewTuple(Int(1)), NewTuple(ints(1, 2)...), NewTuple(ints(2, 1)...),
		NewList(), NewList(Int(1)), NewList(ints(1, 2)...), NewList(ints(2, 1)...),
		NewVariant("A", Unit), NewVariant("B", Unit), NewVariant("A", Int(1)),
		NewSet(), NewSet(ints(1, 2)...), NewSet(ints(1, 2, 3)...), NewSet(NewSet()),
		record("a", 1, "b", 2), record("a", 2, "b", 1), record("a", 1), record("a", 1, "c", 2), record("a", 1, "b", 2, "c", 3),
		NewMap(nil, nil), NewMap(ints(1, 2), ints(3, 4)), NewMap(ints(1, 2), ints(4, 3)), NewMap(ints(1, 3), ints(3, 4)),
	}
}

func TestCompareIsAnOrder(t *testing.T) {
	vs, again := samples(), samples()
	for i, a := range vs {
		for j, b := range again {
			if got := Equal(a, b); got != (i == j) {
				t.Errorf("Equal(%v, %v) = %v", a, b, got)
			}
			if Compare(a, b) != -Compare(b, a) {
				t.Errorf("Compare(%v, %v) = %d, but %d the other way round", a, b, Compare(a, b), Compare(b, a))
			}
			for _, c := range vs {
				if Compare(a, b) < 0 && Compare(b, c) < 0 && Compare(a, c) >= 0 {
					t.Errorf("%v < %v < %v, but not the first < the last", a, b, c)
				}
			}
		}
		if a.Hash() != again[i].Hash() {
			t.Errorf("two hashes for %v", a)
		}
	}
}

// TestDescribedSets checks that a set that is only described is like the listed one.
func TestDescribedSets(t *testing.T) {
	abc := NewSet(ints(1, 2, 3)...)
	var subsets, pairs, maps []Value
	for bits := range 8 {
		var sub []Value
		for i := range 3 {
			if bits>>i&1 != 0 {
				sub = append(sub, Int(i+1))
			}
		}
		subsets = append(subsets, NewSet(sub...))
	}
	for _, a := range ints(1, 2, 3) {
		for _, b := range ints(5, 6) {
			pairs = append(pairs, NewTuple(a, b))
			for _, c := range ints(5, 6) {
				if a == Value(Int(1)) {
					maps = append(maps, NewMap(ints(7, 8), []Value{b, c}))
				}
			}
		}
	}
	for _, c := range []struct {
		described Set
		listed    []Value
		others    []Value
	}{
		{Interval(Int(-1), Int(2)), ints(-1, 0, 1, 2), ints(-2, 3)},
		{Interval(Int(2), Int(1)), nil, ints(1, 2)},
		{Interval(Int(math.MaxInt64-1), Int(math.MaxInt64)), ints(math.MaxInt64-1, math.MaxInt64), []Value{Add(Int(math.MaxInt64), Int(1)), Int(0)}},
		{Powerset(abc), subsets, []Value{NewSet(Int(4)), NewSet(ints(1, 4)...)}},
		{Powerset(Interval(Int(1), Int(3))), subsets, []Value{NewSet(Int(4))}},
		{Powerset(NewSet()), []Value{NewSet()}, []Value{NewSet(Int(1))}},
		{Product(abc, Interval(Int(5), Int(6))), pairs, []Value{NewTuple(ints(1, 7)...), NewTuple(ints(5, 1)...)}},
		{Product(abc, NewSet()), nil, []Value{NewTuple(ints(1, 1)...)}},
		{Maps(NewSet(ints(7, 8)...), NewSet(ints(5, 6)...)), maps, []Value{NewMap(ints(7), ints(5)), NewMap(ints(7, 8), ints(5, 7))}},
		{Maps(NewSet(), NewSet()), []Value{NewMap(nil, nil)}, []Value{NewMap(ints(1), ints(1))}},
		{Maps(abc, NewSet()), nil, []Value{NewMap(nil, nil)}},
	} {
		listed := NewSet(slices.Clone(c.listed)...)
		if !Equal(c.described, listed) || !Equal(listed, c.described) || c.described.Hash() != listed.Hash() {
			t.Errorf("%v is not equal to %v", c.described, listed)
		}
		// The order counts too, since it must not matter to a spec whether a set was listed.
		if got := slices.Collect(c.described.All()); !slices.EqualFunc(got, listed.Elems(), Equal) {
			t.Errorf("%v yields %v, want %v", c.described, got, listed)
		}
		if got := c.described.Size(); got != listed.Size() {
			t.Errorf("%v has the size %v, want %v", c.described, got, listed.Size())
		}
		for _, v := range c.listed {
			if !c.described.Has(v) {
				t.Errorf("%v does not have %v", c.described, v)
			}
		}
		for _, v := range c.others {
			if c.described.Has(v) {
				t.Errorf("%v has %v", c.described, v)
			}
		}
	}
}

// TestArithmetic compares with math/big around the limits of 64 bits.
func TestArithmetic(t *testing.T) {
	var is []*big.Int
	for _, center := range []*big.Int{
		big.NewInt(0), big.NewInt(math.MaxInt64), big.NewInt(math.MinInt64), big.NewInt(1 << 32),
		new(big.Int).Lsh(big.NewInt(1), 100),
	} {
		for d := range int64(5) {
			is = append(is, new(big.Int).Add(center, big.NewInt(d-2)))
		}
	}
	val := func(i *big.Int) Value { return FromBig(new(big.Int).Set(i)) }
	for _, a := range is {
		for _, b := range is {
			x, y := val(a), val(b)
			check := func(op string, got Value, want *big.Int) {
				if !Equal(got, val(want)) || got.String() != want.String() {
					t.Errorf("%v %s %v = %v, want %v", a, op, b, got, want)
				}
			}
			check("+", Add(x, y), new(big.Int).Add(a, b))
			check("-", Sub(x, y), new(big.Int).Sub(a, b))
			check("*", Mul(x, y), new(big.Int).Mul(a, b))
			if b.Sign() != 0 {
				// The quotient is the largest integer that is not above the exact one.
				exact := new(big.Rat).SetFrac(a, b)
				q := toBig(Div(x, y))
				above := new(big.Int).Add(q, big.NewInt(1))
				if new(big.Rat).SetInt(q).Cmp(exact) > 0 || new(big.Rat).SetInt(above).Cmp(exact) <= 0 {
					t.Errorf("%v / %v = %v", a, b, q)
				}
				if b.Sign() > 0 {
					check("%", Mod(x, y), new(big.Int).Sub(a, new(big.Int).Mul(q, b)))
				}
			}
			if CompareInt(x, y) != a.Cmp(b) {
				t.Errorf("CompareInt(%v, %v) = %d", a, b, CompareInt(x, y))
			}
		}
	}
}

// TestDivision has the results of TLC.
func TestDivision(t *testing.T) {
	for _, c := range []struct{ a, b, quotient, rest int64 }{
		{7, 2, 3, 1}, {-7, 2, -4, 1}, {7, -2, -4, 0}, {-7, -2, 3, 0},
		{6, 3, 2, 0}, {-6, 3, -2, 0}, {6, -3, -2, 0}, {-6, -3, 2, 0},
		{-1, 5, -1, 4}, {0, 5, 0, 0}, {0, -5, 0, 0}, {1, 5, 0, 1},
	} {
		if got := Div(Int(c.a), Int(c.b)); got != Value(Int(c.quotient)) {
			t.Errorf("%d / %d = %v, want %d", c.a, c.b, got, c.quotient)
		}
		if c.b > 0 {
			if got := Mod(Int(c.a), Int(c.b)); got != Value(Int(c.rest)) {
				t.Errorf("%d %% %d = %v, want %d", c.a, c.b, got, c.rest)
			}
			continue
		}
		func() {
			defer func() {
				if e, ok := recover().(*Error); !ok || e.Code != "QNT503" {
					t.Errorf("%d %% %d: got %v, want an error", c.a, c.b, e)
				}
			}()
			Mod(Int(c.a), Int(c.b))
		}()
	}
}

func TestImmutable(t *testing.T) {
	m := NewMap(ints(1, 3), ints(10, 30))
	before := fmt.Sprint(m, m.Hash())
	m.Put(Int(2), Int(20))
	m.Put(Int(1), Int(11))
	m.Set(Int(3), Int(33))
	a, b := NewSet(ints(1, 2)...), NewSet(ints(2, 3)...)
	sets := fmt.Sprint(a, b)
	Union(a, b)
	Exclude(a, b)
	Intersect(a, b)
	if fmt.Sprint(m, m.Hash()) != before || fmt.Sprint(a, b) != sets {
		t.Error("an operation changed its argument")
	}
}

func TestTooLarge(t *testing.T) {
	defer func(n int) { maxSize = n }(maxSize)
	maxSize = 1000
	big := Pow(Int(2), Int(1<<20))
	// A set of the largest size is still found in another one.
	full := Interval(Int(1), Int(1000))
	if s := NewSet(full); !s.Has(full) || !Subset(s, s) {
		t.Error("a set does not have its only element")
	}
	for _, f := range []func(){
		func() { Pow(big, Int(1<<20)) },
		func() { Mul(Pow(big, Int(40)), Pow(big, Int(40))) },
		func() {
			Flatten(NewSet(NewSet(ints(1)...), Interval(Int(0), Int(900)), Interval(Int(1000), Int(1900))))
		},
		func() { Union(Interval(Int(0), Int(900)), Interval(Int(1000), Int(1900))) },
		func() { NewList(make([]Value, 1001)...) },
		func() { Integers.Finite() },
		func() { Interval(Int(0), Int(math.MaxInt64)).Finite() },
		func() { Powerset(Interval(Int(1), Int(40))).Finite() },
		func() { Maps(Interval(Int(1), Int(40)), Interval(Int(1), Int(40))).Hash() },
	} {
		func() {
			defer func() {
				err, _ := recover().(error)
				if e := (*Error)(nil); !errors.As(err, &e) {
					t.Errorf("got %v", err)
				}
			}()
			f()
		}()
	}
}

// TestSubset compares Subset, Equal and Has with the elements, for every pair of sets.
func TestSubset(t *testing.T) {
	empty, one := NewSet(), NewSet(Int(1))
	groups := [][]Set{
		{empty, one, NewSet(ints(0, 1, 2)...), Interval(Int(1), Int(1)), Interval(Int(0), Int(2)), Interval(Int(1), Int(5))},
		{empty, Powerset(empty), Powerset(one), Powerset(Interval(Int(0), Int(2))), NewSet(empty, one)},
		{empty, Product(one, one), Product(Interval(Int(0), Int(2)), one), Product(one, empty), NewSet(NewTuple(ints(1, 1)...))},
		{empty, Maps(empty, empty), Maps(empty, one), Maps(one, one), Maps(one, Interval(Int(0), Int(2))), Maps(one, empty)},
	}
	for _, sets := range groups {
		for _, a := range sets {
			for _, b := range sets {
				want := true
				for _, v := range a.Finite().Elems() {
					want = want && slices.ContainsFunc(b.Finite().Elems(), func(w Value) bool { return Equal(v, w) })
				}
				if got := Subset(a, b); got != want {
					t.Errorf("Subset(%v, %v) = %v", a, b, got)
				}
			}
		}
	}
	huge, huger := Interval(Int(1), Int(1<<40)), Interval(Int(0), Int(1<<40))
	for _, c := range []struct {
		a, b Set
		want bool
	}{
		{Naturals, Integers, true}, {Integers, Naturals, false}, {Integers, Integers, true}, {Naturals, one, false},
		{one, Naturals, true}, {huge, Naturals, true}, {huger, huge, false}, {huge, huger, true}, {huge, one, false},
		{one, huge, true}, {empty, Naturals, true}, {Integers, huge, false},
		{Maps(one, Naturals), Maps(one, Integers), true}, {Maps(one, Integers), Maps(one, Naturals), false},
		{Maps(one, Integers), Maps(NewSet(Int(2)), Integers), false}, {Maps(empty, Integers), Maps(empty, one), true},
		{Maps(empty, Integers), Maps(empty, one).Finite(), true},
		{Product(huge, one), Product(huger, one), true}, {Product(huger, one), Product(huge, one), false},
		{Product(Integers, empty), Product(one, one), true}, {Product(Integers, one), NewSet(NewTuple(ints(1, 1)...)), false},
	} {
		if got := Subset(c.a, c.b); got != c.want {
			t.Errorf("Subset(%v, %v) = %v", c.a, c.b, got)
		}
		if got := Equal(c.a, c.b); got != (c.want && Subset(c.b, c.a)) {
			t.Errorf("Equal(%v, %v) = %v", c.a, c.b, got)
		}
	}
	if NewSet(empty, one).Has(huge) || Powerset(one).Has(huge) {
		t.Error("a small set has a huge one")
	}
}

// TestShapes checks that names with a comma are not taken for two names.
func TestShapes(t *testing.T) {
	a, b := ShapeOf("a,b"), ShapeOf("a", "b")
	if a == b || ShapeOf("b", "a") != b || Equal(NewRecord(a, ints(1)), NewRecord(b, ints(1, 2))) {
		t.Error("the shapes are the same")
	}
}
