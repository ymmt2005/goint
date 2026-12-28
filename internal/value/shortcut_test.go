package value

import (
	"fmt"
	"math/rand/v2"
	"runtime"
	"slices"
	"testing"
)

// checkSame compares a value with one that has no shortcuts behind it.
func checkSame(t *testing.T, what string, got, want Value) {
	t.Helper()
	if got.String() != want.String() || got.Hash() != want.Hash() || !Equal(got, want) || Compare(got, want) != 0 {
		t.Fatalf("%s: got %v, want %v", what, got, want)
	}
}

// TestShortcuts compares the operators that return one of their arguments if that is the answer with simple ones. The arguments
// must stay as they are.
func TestShortcuts(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 1))
	random := func() []Value {
		var out []Value
		for range r.IntN(9) {
			out = append(out, Int(r.IntN(10)))
		}
		return out
	}
	set := func(elems []Value) Set {
		// A set keeps the slice.
		elems = slices.Clone(elems)
		if len(elems) == 0 && r.IntN(2) == 0 {
			return Interval(Int(3), Int(2))
		}
		if r.IntN(4) == 0 {
			// The same as described set, if there is one.
			if s := NewSet(slices.Clone(elems)...); len(s.Elems()) > 0 {
				first, last := s.Elems()[0], s.Elems()[len(s.Elems())-1]
				if d := Interval(first, last); Equal(d, s) {
					return d
				}
			}
		}
		return NewSet(elems...)
	}
	same := map[string]int{}
	for range 20_000 {
		a, b := random(), random()
		x, y := set(a), set(b)
		before := fmt.Sprint(NewSet(slices.Clone(a)...), NewSet(slices.Clone(b)...))

		union := Union(x, y)
		checkSame(t, fmt.Sprintf("%v and %v", x, y), union, NewSet(slices.Concat(a, b)...))
		if union == x || union == y {
			same["union"]++
		}

		mask := r.IntN(1 << 10)
		if r.IntN(3) == 0 {
			mask = 1<<10 - 1
		}
		keep := func(v Value) bool { return mask>>v.(Int)&1 != 0 }
		var asked []Value
		filtered := Filter(x, func(v Value) bool { asked = append(asked, v); return keep(v) })
		checkSame(t, fmt.Sprintf("%v filtered with %b", x, mask), filtered, NewSet(slices.DeleteFunc(slices.Clone(a), func(v Value) bool { return !keep(v) })...))
		if !slices.Equal(asked, x.Finite().Elems()) {
			t.Fatalf("the filter of %v asked for %v", x, asked)
		}
		if filtered == x {
			same["filter"]++
		}

		c := random()
		checkSame(t, "flatten", Flatten(NewSet(x, y, set(c))), NewSet(slices.Concat(a, b, c)...))

		if fmt.Sprint(x.Finite(), y.Finite()) != before {
			t.Fatalf("%s became %v %v", before, x, y)
		}

		keys := []Value{Int(0), Int(1), Int(2)}
		vals := []Value{Int(r.IntN(3)), Int(r.IntN(3)), Int(r.IntN(3))}
		m := NewMap(slices.Clone(keys), slices.Clone(vals))
		old := m.String()
		i, v := r.IntN(3), Int(r.IntN(3))
		changed := m.Set(keys[i], v)
		want := slices.Clone(vals)
		want[i] = v
		checkSame(t, "set", changed, NewMap(slices.Clone(keys), want))
		if m.String() != old {
			t.Fatalf("%s became %v", old, m)
		}
		if changed == m {
			same["set"]++
		}

		rec := NewRecord(ShapeOf("a", "b", "c"), slices.Clone(vals))
		old, j, u := rec.String(), r.IntN(3), Int(r.IntN(3))
		names := []string{"a", "b", "c"}
		with := rec.With([]string{names[i], names[j]}, []Value{v, u})
		want = slices.Clone(vals)
		want[i], want[j] = v, u
		checkSame(t, "with", with, NewRecord(ShapeOf(names...), want))
		if rec.String() != old {
			t.Fatalf("%s became %v", old, rec)
		}
		if with == rec {
			same["with"]++
		}
	}
	for _, name := range []string{"with", "union", "filter", "set"} {
		if n := same[name]; n < 1000 || n > 19_000 {
			t.Errorf("%s returned its argument %d times", name, n)
		}
	}
	if got, want := Flatten(Powerset(Interval(Int(1), Int(5)))), Interval(Int(1), Int(5)); !Equal(got, want) {
		t.Errorf("got %v", got)
	}
}

// TestShortcutsNeedNoMemory checks the cases that a search meets again and again.
func TestShortcutsNeedNoMemory(t *testing.T) {
	large, small, none := NewSet(ints(1, 2, 3, 4, 5, 6)...), NewSet(ints(2, 5)...), NewSet()
	m := NewMap(ints(1, 2), ints(3, 4))
	nested := NewSet(none, large)
	yes, no := func(Value) bool { return true }, func(Value) bool { return false }
	rec, names, vals := record("a", 1, "b", 2).(*Record), []string{"b", "a"}, ints(2, 1)
	key, val, big1, big2 := Value(Int(2)), Value(Int(4)), Value(Int(1<<40)), Value(Int(1<<41))
	for name, f := range map[string]func(){
		"union, right":   func() { Union(large, small) },
		"union, left":    func() { Union(small, large) },
		"union, nothing": func() { Union(none, large) },
		"filter, all":    func() { Filter(large, yes) },
		"filter, none":   func() { Filter(large, no) },
		"flatten":        func() { Flatten(nested) },
		"set":            func() { m.Set(key, val) },
		"with":           func() { rec.With(names, vals) },
		"compare":        func() { CompareInt(big1, big2) },
	} {
		if n := testing.AllocsPerRun(100, f); n > 0 {
			t.Errorf("%s: %v allocations", name, n)
		}
	}
}

// TestSmallSetsAreSmall checks that a set does not keep the memory of a larger one that it comes from. A search can have millions of them.
func TestSmallSetsAreSmall(t *testing.T) {
	var elems []Value
	for i := range 1000 {
		elems = append(elems, Int(i))
	}
	large, few := NewSet(elems...), NewSet(ints(3, 500, 999)...)
	var parts []Value
	for i := range 100 {
		parts = append(parts, NewSet(ints(1, 2, i%3)...))
	}
	for name, s := range map[string]*FiniteSet{
		"filter, the first ones":  Filter(large, func(v Value) bool { return v.(Int) < 3 }),
		"filter, one in between":  Filter(large, func(v Value) bool { return v.(Int) == 500 }),
		"filter, some everywhere": Filter(large, few.Has),
		"filter, nearly all":      Filter(large, func(v Value) bool { return v.(Int) != 500 }),
		"exclude":                 Exclude(large, NewSet(elems[2:]...)).Finite(),
		"intersect":               Intersect(large, few).Finite(),
		"many the same":           NewSet(slices.Repeat(ints(7), 1000)...),
		"flatten":                 Flatten(NewSet(parts...)),
		"union":                   Union(large, NewSet(ints(5000)...)),
	} {
		if c, n := cap(s.elems), len(s.elems); n == 0 || c > 2*n+4 {
			t.Errorf("%s: room for %d elements, and there are %d", name, c, n)
		}
	}
}

// TestSetsNeedLittleMemory checks what a few results from large sets need on the way. An element takes 16 bytes.
func TestSetsNeedLittleMemory(t *testing.T) {
	const n = 1 << 18
	large := Interval(Int(0), Int(n-1)).Finite()
	need := func(f func()) uint64 {
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		f()
		runtime.ReadMemStats(&after)
		return after.TotalAlloc - before.TotalAlloc
	}
	for name, keep := range map[string]func(i int) bool{
		"first": func(i int) bool { return i < 9 },
		"some":  func(i int) bool { return i == 5 || i == n/2 },
		"last":  func(i int) bool { return i > n-9 },
	} {
		if got := need(func() { Filter(large, func(v Value) bool { return keep(int(v.(Int))) }) }); got > 1<<14 {
			t.Errorf("%s: %d bytes", name, got)
		}
	}

	defer SetLimits(1<<16, 1<<16)()
	// There are no more subsets of 16 elements than the limit allows, but they have eight times as many elements together. With 17, their number alone is too large.
	for n, most := range map[int]uint64{16: 9 << 20, 17: 1 << 14, 62: 1 << 14, 99: 1 << 14} {
		if got := need(func() {
			defer func() {
				if recover() == nil {
					t.Error("no error")
				}
			}()
			Flatten(Powerset(Interval(Int(1), Int(n))))
		}); got > most {
			t.Errorf("flatten %d: %d bytes", n, got)
		}
	}
}
