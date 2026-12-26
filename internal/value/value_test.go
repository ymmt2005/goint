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
		if got := NewSet(slices.Collect(c.described.All())...); !Equal(got, listed) {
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
				check("/", Div(x, y), new(big.Int).Quo(a, b))
				check("%", Mod(x, y), new(big.Int).Rem(a, b))
			}
			if CompareInt(x, y) != a.Cmp(b) {
				t.Errorf("CompareInt(%v, %v) = %d", a, b, CompareInt(x, y))
			}
		}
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
	for _, f := range []func(){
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
