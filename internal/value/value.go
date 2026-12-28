// Package value has the values that a Quint spec computes with.
//
// Values are immutable, and safe for concurrent use. Each has one canonical form
// whatever built it, so that states can be compared: Set(1, 2) equals 1.to(2).
//
// Operations panic with an *Error if a spec uses them wrongly, such as when it reads
// a key that a map does not have. The evaluator recovers these.
package value

import (
	"cmp"
	"fmt"
	"hash/maphash"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// Value is a value of a spec: Bool, Int, *BigInt, *Str, *Tuple, *List, *Record,
// *Variant, *Map, or a Set.
type Value interface {
	// Hash returns the same number for equal values, within one process.
	Hash() uint64
	// String returns the value in the syntax of Quint.
	String() string
}

// Error is a mistake in a spec that shows only when it runs. The codes are Quint's.
type Error struct {
	Code    string
	Message string
}

func (e *Error) Error() string { return "[" + e.Code + "] " + e.Message }

// Fail panics with an *Error.
func Fail(code, format string, args ...any) {
	panic(&Error{Code: code, Message: fmt.Sprintf(format, args...)})
}

var seed = maphash.MakeSeed()

// Mix combines two hashes. The order matters.
func Mix(h, x uint64) uint64 {
	h ^= x + 0x9e3779b97f4a7c15 + (h << 6) + (h >> 2)
	h ^= h >> 32
	h *= 0xd6e8feb86659fd93
	h ^= h >> 32
	return h
}

// Different kinds of values start from different hashes.
const (
	hashBool uint64 = iota + 1
	hashInt
	hashTuple
	hashList
	hashRecord
	hashVariant
	hashSet
	hashMap
)

func hashAll(h uint64, vs []Value) uint64 {
	h = Mix(h, uint64(len(vs)))
	for _, v := range vs {
		h = Mix(h, v.Hash())
	}
	return h
}

// Bool is a Boolean.
type Bool bool

func (b Bool) Hash() uint64 {
	if b {
		return Mix(hashBool, 1)
	}
	return Mix(hashBool, 0)
}
func (b Bool) String() string { return strconv.FormatBool(bool(b)) }

// Int is an integer that fits in 64 bits. Larger ones are a *BigInt.
type Int int64

func (i Int) Hash() uint64   { return Mix(hashInt, uint64(i)) }
func (i Int) String() string { return strconv.FormatInt(int64(i), 10) }

// BigInt is an integer that does not fit in 64 bits.
type BigInt struct{ i *big.Int }

func (i *BigInt) Hash() uint64   { return Mix(hashInt, maphash.Bytes(seed, i.i.Bytes())) }
func (i *BigInt) String() string { return i.i.String() }

// FromBig returns the canonical value of an integer, which it takes over.
func FromBig(i *big.Int) Value {
	if i.IsInt64() {
		return Int(i.Int64())
	}
	return &BigInt{i}
}

func toBig(v Value) *big.Int {
	switch v := v.(type) {
	case Int:
		return big.NewInt(int64(v))
	case *BigInt:
		return v.i
	}
	Fail("QNT000", "%v is no integer", v)
	return nil
}

// Str is a string.
type Str struct {
	s string
	h uint64
}

// NewStr returns a string.
func NewStr(s string) *Str { return &Str{s, maphash.String(seed, s)} }

func (s *Str) Hash() uint64   { return s.h }
func (s *Str) String() string { return `"` + s.s + `"` }

// Text returns the string without quotes.
func (s *Str) Text() string { return s.s }

// Tuple is a tuple. The one without elements is the unit.
type Tuple struct {
	elems []Value
	h     uint64
}

// Unit is the empty tuple, which a variant without a value has.
var Unit = NewTuple()

// NewTuple returns a tuple, and takes elems over.
func NewTuple(elems ...Value) *Tuple {
	normalAll(elems)
	return &Tuple{elems, hashAll(hashTuple, elems)}
}

func (t *Tuple) Hash() uint64   { return t.h }
func (t *Tuple) String() string { return join("(", t.elems, ")") }

// Elems returns the elements. Do not change them.
func (t *Tuple) Elems() []Value { return t.elems }

// At returns an element, counted from 0.
func (t *Tuple) At(i int) Value {
	if i < 0 || i >= len(t.elems) {
		Fail("QNT510", "Out of bounds, item %d of a tuple of %d", i+1, len(t.elems))
	}
	return t.elems[i]
}

// List is a list.
type List struct {
	elems []Value
	h     uint64
}

// NewList returns a list, and takes elems over. It fails if there are more than maxSize.
func NewList(elems ...Value) *List {
	Count(Int(len(elems)), "The list")
	normalAll(elems)
	return &List{elems, hashAll(hashList, elems)}
}

func (l *List) Hash() uint64   { return l.h }
func (l *List) String() string { return join("[", l.elems, "]") }

// Elems returns the elements. Do not change them.
func (l *List) Elems() []Value { return l.elems }

// Variant is a value of a sum type.
type Variant struct {
	tag string
	val Value
	h   uint64
}

// NewVariant returns a variant. Its value is Unit if it has none.
func NewVariant(tag string, val Value) *Variant {
	val = Normal(val)
	return &Variant{tag, val, Mix(Mix(hashVariant, maphash.String(seed, tag)), val.Hash())}
}

func (v *Variant) Hash() uint64 { return v.h }
func (v *Variant) String() string {
	if Equal(v.val, Unit) {
		return v.tag
	}
	return v.tag + "(" + v.val.String() + ")"
}

// Tag returns the label.
func (v *Variant) Tag() string { return v.tag }

// Value returns what the label carries.
func (v *Variant) Value() Value { return v.val }

func join[V Value](open string, vs []V, closing string) string {
	var b strings.Builder
	b.WriteString(open)
	for i, v := range vs {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(v.String())
	}
	b.WriteString(closing)
	return b.String()
}

// Normal returns the canonical form of a value: it lists the elements of a set that
// was only described so far.
func Normal(v Value) Value {
	switch v := v.(type) {
	case *FiniteSet:
		return v
	case Set:
		return v.Finite()
	}
	return v
}

// Settle returns the canonical form of a value that is used often. It leaves a large set
// as it is, since the spec may only ask whether something is in it.
func Settle(v Value) Value {
	// So this cannot fail, and whoever settles a value gets the same as whoever does not. Only the text of the two can differ, such as Set(1, 2) and 1.to(2).
	large := min(1<<12, maxSize)
	if s, ok := v.(Set); ok {
		if _, ok := s.atMost(large); ok {
			return s.Finite()
		}
	}
	return v
}

func normalAll(vs []Value) {
	for i, v := range vs {
		vs[i] = Normal(v)
	}
}

// Equal reports whether two values are equal.
func Equal(a, b Value) bool {
	if a == b {
		return true
	}
	switch x := a.(type) {
	case Bool, Int:
		return false
	case Set:
		if y, ok := b.(Set); ok {
			if equal, known := sameDescription(x, y); known {
				return equal
			}
		}
	}
	a, b = Normal(a), Normal(b)
	return a.Hash() == b.Hash() && Compare(a, b) == 0
}

func rank(v Value) int {
	switch v.(type) {
	case Bool:
		return 0
	case Int, *BigInt:
		return 1
	case *Str:
		return 2
	case *Variant:
		return 3
	case *Tuple:
		return 4
	case *Record:
		return 5
	case *List:
		return 6
	case Set:
		return 7
	case *Map:
		return 8
	}
	Fail("QNT000", "An operator cannot be part of a value")
	return 0
}

// Compare orders all values. The order means nothing to a spec, but it is the same in
// every run.
func Compare(a, b Value) int {
	if a == b {
		return 0
	}
	switch a := a.(type) {
	case Int:
		if b, ok := b.(Int); ok {
			return cmp.Compare(a, b)
		}
	case *Str:
		if b, ok := b.(*Str); ok {
			return strings.Compare(a.s, b.s)
		}
	case *Variant:
		if b, ok := b.(*Variant); ok {
			if c := strings.Compare(a.tag, b.tag); c != 0 {
				return c
			}
			return Compare(a.val, b.val)
		}
	case *Tuple:
		if b, ok := b.(*Tuple); ok {
			return compareAll(a.elems, b.elems)
		}
	case *Record:
		if b, ok := b.(*Record); ok {
			if a.shape != b.shape {
				return slices.Compare(a.shape.names, b.shape.names)
			}
			return compareAll(a.vals, b.vals)
		}
	case *List:
		if b, ok := b.(*List); ok {
			return compareAll(a.elems, b.elems)
		}
	case Set:
		if b, ok := b.(Set); ok {
			return compareAll(a.Finite().elems, b.Finite().elems)
		}
	case *Map:
		if b, ok := b.(*Map); ok {
			if c := compareAll(a.keys, b.keys); c != 0 {
				return c
			}
			return compareAll(a.vals, b.vals)
		}
	case Bool:
		if b, ok := b.(Bool); ok {
			if b {
				return -1
			}
			return 1
		}
	}
	if c := cmp.Compare(rank(a), rank(b)); c != 0 {
		return c
	}
	return toBig(a).Cmp(toBig(b))
}

// compareAll puts the shorter one first, which is cheap to find out.
func compareAll(a, b []Value) int {
	if c := cmp.Compare(len(a), len(b)); c != 0 {
		return c
	}
	for i := range a {
		if c := Compare(a[i], b[i]); c != 0 {
			return c
		}
	}
	return 0
}
