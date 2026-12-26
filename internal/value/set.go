package value

import (
	"iter"
	"math/big"
	"slices"
)

// Set is a set. A *FiniteSet lists its elements. The others only describe them, so
// that a spec can use a set that is too large to list.
type Set interface {
	Value
	// Has reports whether an element is in the set.
	Has(Value) bool
	// Size returns how many elements the set has.
	Size() Value
	// All yields the elements, in the same order in every run.
	All() iter.Seq[Value]
	// Finite lists the elements. It panics if there are too many.
	Finite() *FiniteSet
	// atMost returns the number of elements if it is at most n, and otherwise false. It
	// never panics. It is also false if the set needs a larger one to list its elements.
	atMost(n int) (int, bool)
}

// sameDescription compares two sets without listing their elements, if that is possible.
func sameDescription(a, b Set) (equal, known bool) {
	if _, ok := a.(*FiniteSet); ok {
		if _, ok := b.(*FiniteSet); ok {
			return false, false
		}
	}
	x, xok := a.(*infinite)
	y, yok := b.(*infinite)
	if xok && yok {
		return x.name == y.name, true
	}
	if xok || yok {
		// The other one is a product or a set of maps, which has no integers, or it is finite.
		return false, true
	}
	i, iok := a.(*interval)
	j, jok := b.(*interval)
	if iok && jok {
		return *i == *j, true
	}
	const large = 1 << 12
	if _, ok := a.atMost(large); ok {
		if _, ok := b.atMost(large); ok {
			return false, false
		}
	}
	// It takes long to list one of them, and maybe the sizes differ.
	n, nok := knownSize(a)
	m, mok := knownSize(b)
	return false, nok && mok && CompareInt(n, m) != 0
}

// knownSize returns the size of a set for which this cannot fail.
func knownSize(s Set) (Value, bool) {
	switch s.(type) {
	case *FiniteSet, *interval, *powerset:
		return s.Size(), true
	}
	return nil, false
}

// maxSize is how many elements Finite lists at most.
const maxSize = 1 << 24

func tooLarge(what string) {
	Fail("QNT501", "%s has too many elements to list them", what)
}

// FiniteSet is a set that lists its elements, in order.
type FiniteSet struct {
	elems []Value
	h     uint64
}

func sortedSet(elems []Value) *FiniteSet { return &FiniteSet{elems, hashAll(hashSet, elems)} }

// NewSet returns a set, and takes elems over.
func NewSet(elems ...Value) *FiniteSet {
	normalAll(elems)
	if !slices.IsSortedFunc(elems, Compare) {
		slices.SortFunc(elems, Compare)
	}
	return sortedSet(slices.CompactFunc(elems, Equal))
}

// Elems returns the elements in order. Do not change them.
func (s *FiniteSet) Elems() []Value       { return s.elems }
func (s *FiniteSet) Hash() uint64         { return s.h }
func (s *FiniteSet) String() string       { return "Set" + join("(", s.elems, ")") }
func (s *FiniteSet) Size() Value          { return Int(len(s.elems)) }
func (s *FiniteSet) All() iter.Seq[Value] { return slices.Values(s.elems) }
func (s *FiniteSet) Finite() *FiniteSet   { return s }
func (s *FiniteSet) atMost(n int) (int, bool) {
	return len(s.elems), len(s.elems) <= n
}
func (s *FiniteSet) Has(v Value) bool {
	_, ok := slices.BinarySearchFunc(s.elems, Normal(v), Compare)
	return ok
}

// Filter returns the elements that keep accepts.
func Filter(s Set, keep func(Value) bool) *FiniteSet {
	var out []Value
	for _, v := range s.Finite().elems {
		if keep(v) {
			out = append(out, v)
		}
	}
	return sortedSet(out)
}

// Union returns the elements of either set.
func Union(a, b Set) *FiniteSet {
	x, y := a.Finite(), b.Finite()
	if len(x.elems) == 0 {
		return y
	}
	if len(y.elems) == 0 {
		return x
	}
	out := make([]Value, 0, len(x.elems)+len(y.elems))
	i, j := 0, 0
	for i < len(x.elems) && j < len(y.elems) {
		c := Compare(x.elems[i], y.elems[j])
		if c <= 0 {
			out = append(out, x.elems[i])
			i++
			if c == 0 {
				j++
			}
			continue
		}
		out = append(out, y.elems[j])
		j++
	}
	return sortedSet(append(append(out, x.elems[i:]...), y.elems[j:]...))
}

// Intersect returns the elements of both sets. Like Quint, it refuses an infinite one.
func Intersect(a, b Set) *FiniteSet {
	mustBeFinite(a, b)
	return Filter(a, b.Has)
}

// Exclude returns the elements of a that b does not have. Like Quint, it refuses an
// infinite one.
func Exclude(a, b Set) *FiniteSet {
	mustBeFinite(a, b)
	return Filter(a, func(v Value) bool { return !b.Has(v) })
}

func mustBeFinite(sets ...Set) {
	for _, s := range sets {
		if i, ok := s.(*infinite); ok {
			i.Finite()
		}
	}
}

// Subset reports whether b has all elements of a.
func Subset(a, b Set) bool {
	for v := range a.All() {
		if !b.Has(v) {
			return false
		}
	}
	return true
}

// Flatten returns the elements of the elements.
func Flatten(s Set) *FiniteSet {
	var out []Value
	for v := range s.All() {
		out = append(out, v.(Set).Finite().elems...)
		Count(Int(len(out)), "The flattened set")
	}
	return NewSet(out...)
}

// interval is the set of the integers from first to last.
type interval struct{ first, last int64 }

// Interval returns the set of the integers from first to last.
func Interval(first, last Value) Set {
	a, aok := first.(Int)
	b, bok := last.(Int)
	if CompareInt(first, last) > 0 {
		return sortedSet(nil)
	}
	if !aok || !bok {
		Fail("QNT501", "The integers from %v to %v do not fit in 64 bits", first, last)
	}
	return &interval{int64(a), int64(b)}
}

func (s *interval) Hash() uint64 { return s.Finite().Hash() }
func (s *interval) String() string {
	return Int(s.first).String() + ".to(" + Int(s.last).String() + ")"
}
func (s *interval) Has(v Value) bool {
	i, ok := v.(Int)
	return ok && s.first <= int64(i) && int64(i) <= s.last
}
func (s *interval) Size() Value { return Add(Sub(Int(s.last), Int(s.first)), Int(1)) }
func (s *interval) All() iter.Seq[Value] {
	return func(yield func(Value) bool) {
		for i := s.first; yield(Int(i)) && i < s.last; i++ {
		}
	}
}
func (s *interval) Finite() *FiniteSet { return list(s, s.String()) }
func (s *interval) atMost(n int) (int, bool) {
	size, ok := s.Size().(Int)
	return int(size), ok && int64(size) <= int64(n)
}

// infinite is the set of all integers from min on, or of all if min is nil.
type infinite struct {
	name string
	min  Value
}

// Integers and Naturals are the infinite sets Int and Nat.
var (
	Integers Set = &infinite{"Int", nil}
	Naturals Set = &infinite{"Nat", Int(0)}
)

func (s *infinite) Hash() uint64     { return s.Finite().Hash() }
func (s *infinite) String() string   { return s.name }
func (s *infinite) Has(v Value) bool { return s.min == nil || CompareInt(v, s.min) >= 0 }
func (s *infinite) Size() Value {
	Fail("QNT501", "%s is infinite", s.name)
	return nil
}
func (s *infinite) All() iter.Seq[Value] { return s.Finite().All() }
func (s *infinite) Finite() *FiniteSet {
	tooLarge("The infinite set " + s.name)
	return nil
}
func (s *infinite) atMost(int) (int, bool) { return 0, false }

// powerset is the set of all subsets of a set.
type powerset struct{ of *FiniteSet }

// Powerset returns the set of all subsets of a set.
func Powerset(s Set) Set { return &powerset{s.Finite()} }

func (s *powerset) Hash() uint64     { return s.Finite().Hash() }
func (s *powerset) String() string   { return s.of.String() + ".powerset()" }
func (s *powerset) Has(v Value) bool { return Subset(v.(Set), s.of) }
func (s *powerset) Size() Value {
	return FromBig(new(big.Int).Lsh(big.NewInt(1), uint(len(s.of.elems))))
}
func (s *powerset) All() iter.Seq[Value] {
	if len(s.of.elems) > 62 {
		tooLarge("The powerset")
	}
	return func(yield func(Value) bool) {
		for bits := range uint64(1) << len(s.of.elems) {
			var sub []Value
			for i, v := range s.of.elems {
				if bits>>i&1 != 0 {
					sub = append(sub, v)
				}
			}
			if !yield(sortedSet(sub)) {
				return
			}
		}
	}
}
func (s *powerset) Finite() *FiniteSet { return list(s, "The powerset") }
func (s *powerset) atMost(n int) (int, bool) {
	size, ok := s.Size().(Int)
	return int(size), ok && int64(size) <= int64(n)
}

func list(s Set, what string) *FiniteSet {
	elems := make([]Value, 0, Count(s.Size(), what))
	return NewSet(slices.AppendSeq(elems, s.All())...)
}

// product is the set of all tuples with one element of each set.
type product struct{ of []Set }

// Product returns the set of all tuples with one element of each set.
func Product(of ...Set) Set { return &product{of} }

func (s *product) Hash() uint64   { return s.Finite().Hash() }
func (s *product) String() string { return s.Finite().String() }
func (s *product) Has(v Value) bool {
	for i, e := range v.(*Tuple).elems {
		if !s.of[i].Has(e) {
			return false
		}
	}
	return true
}
func (s *product) Size() Value {
	n := Value(Int(1))
	for _, o := range s.of {
		n = Mul(n, o.Size())
	}
	return n
}
func (s *product) All() iter.Seq[Value] {
	return func(yield func(Value) bool) {
		sets := make([][]Value, len(s.of))
		for i, o := range s.of {
			sets[i] = o.Finite().elems
		}
		combine(sets, func(vs []Value) bool { return yield(NewTuple(vs...)) })
	}
}
func (s *product) Finite() *FiniteSet { return list(s, "The set of tuples") }
func (s *product) atMost(n int) (int, bool) {
	size := 1
	for _, o := range s.of {
		m, ok := o.atMost(n)
		if !ok {
			return 0, false
		}
		// Each factor is small, so this does not overflow before the check.
		if size *= m; size > n {
			return 0, false
		}
	}
	return size, true
}

// combine calls yield with every choice of one element of each set, until it returns
// false. Each call gets a slice of its own.
func combine(sets [][]Value, yield func([]Value) bool) {
	at := make([]int, len(sets))
	for _, s := range sets {
		if len(s) == 0 {
			return
		}
	}
	for {
		vs := make([]Value, len(sets))
		for i, j := range at {
			vs[i] = sets[i][j]
		}
		if !yield(vs) {
			return
		}
		i := len(at) - 1
		for ; i >= 0; i-- {
			if at[i]++; at[i] < len(sets[i]) {
				break
			}
			at[i] = 0
		}
		if i < 0 {
			return
		}
	}
}

// mapSet is the set of all maps from one set to another.
type mapSet struct {
	from *FiniteSet
	to   Set
}

// Maps returns the set of all maps that have the keys from, and values of to.
func Maps(from, to Set) Set { return &mapSet{from.Finite(), to} }

func (s *mapSet) Hash() uint64   { return s.Finite().Hash() }
func (s *mapSet) String() string { return s.from.String() + ".setOfMaps(" + s.to.String() + ")" }
func (s *mapSet) Has(v Value) bool {
	m := v.(*Map)
	return Equal(m.Keys(), s.from) && !slices.ContainsFunc(m.vals, func(v Value) bool { return !s.to.Has(v) })
}
func (s *mapSet) Size() Value {
	if len(s.from.elems) == 0 {
		return Int(1)
	}
	return Pow(s.to.Size(), Int(len(s.from.elems)))
}
func (s *mapSet) All() iter.Seq[Value] {
	return func(yield func(Value) bool) {
		if len(s.from.elems) == 0 {
			yield(newMap(nil, nil))
			return
		}
		sets := make([][]Value, len(s.from.elems))
		for i := range sets {
			sets[i] = s.to.Finite().elems
		}
		combine(sets, func(vs []Value) bool { return yield(newMap(s.from.elems, vs)) })
	}
}
func (s *mapSet) Finite() *FiniteSet { return list(s, "The set of maps") }
func (s *mapSet) atMost(n int) (int, bool) {
	m, ok := s.to.atMost(n)
	if !ok {
		return 0, false
	}
	size := 1
	for range s.from.elems {
		if size *= m; size > n || size == 0 {
			break
		}
	}
	return size, size <= n
}
