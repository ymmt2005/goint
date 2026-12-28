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
	// All yields the elements in the order of Compare, as Finite lists them. So it makes no
	// difference to a spec whether a set was listed.
	All() iter.Seq[Value]
	// Finite lists the elements. It panics if there are too many.
	Finite() *FiniteSet
	// atMost returns the number of elements if it is at most n, and otherwise false. It
	// never panics.
	atMost(n int) (int, bool)
	// pick returns the element that a choice stands for. The set must not be empty.
	pick(*Choice) Value
}

// isEmpty reports whether a set has no element. It never fails.
func isEmpty(s Set) bool {
	_, ok := s.atMost(0)
	return ok
}

// sameDescription compares two sets without listing their elements, if one of them is
// large. Small ones are compared faster by their elements.
func sameDescription(a, b Set) (equal, known bool) {
	_, aListed := a.(*FiniteSet)
	_, bListed := b.(*FiniteSet)
	if aListed && bListed {
		return false, false
	}
	if _, ok := a.atMost(largeSize); ok {
		if _, ok := b.atMost(largeSize); ok {
			return false, false
		}
	}
	return Subset(a, b) && Subset(b, a), true
}

// maxSize is how many elements a FiniteSet or a List has at most. So one step of a loop in
// a spec takes a limited time and memory.
var maxSize = 1 << 24

// largeSize is up to how many elements two sets are compared by their elements.
var largeSize = 1 << 12

// SetLimits changes maxSize and largeSize for a test, until it calls undo.
func SetLimits(most, large int) (undo func()) {
	m, l := maxSize, largeSize
	maxSize, largeSize = most, large
	return func() { maxSize, largeSize = m, l }
}

func tooLarge(what string) {
	Fail("QNT501", "%s has too many elements", what)
}

// FiniteSet is a set that lists its elements, in order.
type FiniteSet struct {
	elems []Value
	h     uint64
}

// emptySet is the only FiniteSet without elements.
var emptySet = &FiniteSet{nil, hashAll(hashSet, nil)}

// sortedSet makes every other FiniteSet, so none has more than maxSize elements.
func sortedSet(elems []Value) *FiniteSet {
	if len(elems) == 0 {
		return emptySet
	}
	checkSize(int64(len(elems)), "The set")
	if cap(elems) > 2*len(elems) {
		// The set can stay for long, such as in a state, and must not keep the memory of a larger one.
		elems = slices.Clone(elems)
	}
	return &FiniteSet{elems, hashAll(hashSet, elems)}
}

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
	if set, ok := v.(Set); ok {
		if _, ok := set.atMost(maxSize); !ok {
			// Each element is a *FiniteSet, and those have at most maxSize elements.
			return false
		}
	}
	_, ok := slices.BinarySearchFunc(s.elems, Normal(v), Compare)
	return ok
}

// Filter returns the elements that keep accepts.
func Filter(s Set, keep func(Value) bool) *FiniteSet {
	of := s.Finite()
	// Often, all or none are left. There is no need for memory then.
	kept := 0
	for kept < len(of.elems) && keep(of.elems[kept]) {
		kept++
	}
	if kept == len(of.elems) {
		return of
	}
	out := append([]Value(nil), of.elems[:kept]...)
	for _, v := range of.elems[kept+1:] {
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
	// Often, one of them has few elements, and the other one has them already.
	if len(y.elems) < len(x.elems) {
		x, y = y, x
	}
	if len(x.elems) <= 4 && !slices.ContainsFunc(x.elems, func(v Value) bool { return !y.Has(v) }) {
		return y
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

// Intersect returns the elements of both sets. Like Quint, it refuses Int and Nat. Quint
// also refuses the infinite sets made of these, which this does only if it must list them.
func Intersect(a, b Set) *FiniteSet {
	refuseNumbers(a, b)
	return Filter(a, b.Has)
}

// Exclude returns the elements of a that b does not have. It refuses the same sets as
// Intersect.
func Exclude(a, b Set) *FiniteSet {
	refuseNumbers(a, b)
	return Filter(a, func(v Value) bool { return !b.Has(v) })
}

// refuseNumbers fails for Int and Nat.
func refuseNumbers(sets ...Set) {
	for _, s := range sets {
		if i, ok := s.(*infinite); ok {
			i.Finite()
		}
	}
}

// Subset reports whether b has all elements of a. It takes at most maxSize steps, also for
// sets that are too large to list.
func Subset(a, b Set) bool {
	if isEmpty(a) {
		return true
	}
	// Two sets of the same kind have an answer that needs no elements.
	switch a := a.(type) {
	case *infinite:
		b, ok := b.(*infinite)
		return ok && (b.min == nil || a.min != nil)
	case *interval:
		switch b := b.(type) {
		case *interval:
			return b.first <= a.first && a.last <= b.last
		case *infinite:
			return b.Has(Int(a.first))
		}
	case *powerset:
		if b, ok := b.(*powerset); ok {
			return Subset(a.of, b.of)
		}
	case *product:
		if b, ok := b.(*product); ok {
			for i, o := range a.of {
				if !Subset(o, b.of[i]) {
					return false
				}
			}
			return true
		}
	case *mapSet:
		if b, ok := b.(*mapSet); ok {
			return Equal(a.from, b.from) && (isEmpty(a.from) || Subset(a.to, b.to))
		}
	}
	// Now at least one of them lists its elements.
	if n, ok := b.atMost(maxSize); ok {
		if _, ok := a.atMost(n); !ok {
			return false
		}
	}
	for v := range a.All() {
		if !b.Has(v) {
			return false
		}
	}
	return true
}

// Flatten returns the elements of the elements.
func Flatten(s Set) *FiniteSet {
	list, ok := s.(*FiniteSet)
	if !ok {
		// Of the sets that describe their elements, only a powerset has sets. They must not all be in memory before the result is too large.
		Count(s.Size(), "The powerset")
		var out []Value
		for v := range s.All() {
			out = append(out, v.(Set).Finite().elems...)
			checkSize(int64(len(out)), "The flattened set")
		}
		return NewSet(out...)
	}
	n, used := 0, 0
	var last *FiniteSet
	for _, v := range list.elems {
		if f := v.(Set).Finite(); len(f.elems) > 0 {
			last, used, n = f, used+1, n+len(f.elems)
			checkSize(int64(n), "The flattened set")
		}
	}
	switch used {
	case 0:
		return emptySet
	case 1:
		return last
	}
	out := make([]Value, 0, n)
	for _, v := range list.elems {
		out = append(out, v.(Set).Finite().elems...)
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
		n := len(s.of.elems)
		// at has the places of the elements of one subset. Smaller subsets come first.
		at := make([]int, 0, n)
		for size := range n + 1 {
			at = at[:size]
			for i := range at {
				at[i] = i
			}
			for {
				sub := make([]Value, size)
				for i, j := range at {
					sub[i] = s.of.elems[j]
				}
				if !yield(sortedSet(sub)) {
					return
				}
				// Move the last place that can move, and put the others right after it.
				i := size - 1
				for i >= 0 && at[i] == n-size+i {
					i--
				}
				if i < 0 {
					break
				}
				at[i]++
				for j := i + 1; j < size; j++ {
					at[j] = at[j-1] + 1
				}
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

func (s *product) Hash() uint64 { return s.Finite().Hash() }
func (s *product) String() string {
	if f, ok := Settle(s).(*FiniteSet); ok {
		return f.String()
	}
	return "tuples" + join("(", s.of, ")")
}
func (s *product) Has(v Value) bool {
	for i, e := range v.(*Tuple).elems {
		if !s.of[i].Has(e) {
			return false
		}
	}
	return true
}
func (s *product) Size() Value {
	if isEmpty(s) {
		return Int(0)
	}
	n := Value(Int(1))
	for _, o := range s.of {
		n = Mul(n, o.Size())
	}
	return n
}
func (s *product) All() iter.Seq[Value] {
	return func(yield func(Value) bool) {
		if isEmpty(s) {
			return
		}
		sets := make([][]Value, len(s.of))
		for i, o := range s.of {
			sets[i] = o.Finite().elems
		}
		combine(sets, func(vs []Value) bool { return yield(NewTuple(vs...)) })
	}
}
func (s *product) Finite() *FiniteSet { return list(s, "The set of tuples") }
func (s *product) atMost(n int) (int, bool) {
	size, small := 1, true
	for _, o := range s.of {
		m, ok := o.atMost(n)
		if ok && m == 0 {
			return 0, true
		}
		// Each factor is small, so this does not overflow before the check.
		if small = small && ok; small {
			size *= m
			small = size <= n
		}
	}
	return size, small && size <= n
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
	if len(s.from.elems) == 0 {
		return 1, n >= 1
	}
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
