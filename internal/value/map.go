package value

import (
	"slices"
	"strings"
)

// Map is a map. Its keys are sorted.
type Map struct {
	keys, vals []Value
	h          uint64
}

func newMap(keys, vals []Value) *Map {
	return &Map{keys, vals, hashAll(hashAll(hashMap, keys), vals)}
}

// NewMap returns a map from keys to the values at the same places, and takes both over.
// The last value of a key counts.
func NewMap(keys, vals []Value) *Map {
	normalAll(keys)
	normalAll(vals)
	if ascending(keys) {
		return newMap(keys, vals)
	}
	order := make([]int, len(keys))
	for i := range order {
		order[i] = i
	}
	slices.SortStableFunc(order, func(i, j int) int { return Compare(keys[i], keys[j]) })
	var ks, vs []Value
	for _, i := range order {
		if n := len(ks); n > 0 && Equal(ks[n-1], keys[i]) {
			vs[n-1] = vals[i]
			continue
		}
		ks, vs = append(ks, keys[i]), append(vs, vals[i])
	}
	return newMap(ks, vs)
}

// ascending reports whether each value is smaller than the next one.
func ascending(vs []Value) bool {
	for i := 1; i < len(vs); i++ {
		if Compare(vs[i-1], vs[i]) >= 0 {
			return false
		}
	}
	return true
}

func (m *Map) Hash() uint64 { return m.h }
func (m *Map) String() string {
	var b strings.Builder
	b.WriteString("Map(")
	for i, k := range m.keys {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(k.String() + " -> " + m.vals[i].String())
	}
	b.WriteString(")")
	return b.String()
}

// Len returns how many keys there are.
func (m *Map) Len() int { return len(m.keys) }

// Keys returns the set of the keys.
func (m *Map) Keys() *FiniteSet { return sortedSet(m.keys) }

// Lookup returns the value of a key, and whether the map has the key.
func (m *Map) Lookup(k Value) (Value, bool) {
	i, ok := slices.BinarySearchFunc(m.keys, Normal(k), Compare)
	if !ok {
		return nil, false
	}
	return m.vals[i], true
}

// Get returns the value of a key that the map has.
func (m *Map) Get(k Value) Value {
	v, ok := m.Lookup(k)
	if !ok {
		Fail("QNT507", "Called 'get' with a non-existing key. Key is %v. Map has keys: %v", Settle(k), m.Keys())
	}
	return v
}

// Set returns the map with another value for a key that it has.
func (m *Map) Set(k, v Value) *Map {
	i, ok := slices.BinarySearchFunc(m.keys, Normal(k), Compare)
	if !ok {
		Fail("QNT507", "Called 'set' with a non-existing key. Key is %v. Map has keys: %v", Settle(k), m.Keys())
	}
	v = Normal(v)
	if Equal(m.vals[i], v) {
		return m
	}
	vals := slices.Clone(m.vals)
	vals[i] = v
	return newMap(m.keys, vals)
}

// Put returns the map with a value for a key, which may be new.
func (m *Map) Put(k, v Value) *Map {
	k = Normal(k)
	i, ok := slices.BinarySearchFunc(m.keys, k, Compare)
	if ok {
		return m.Set(k, v)
	}
	return newMap(slices.Insert(slices.Clone(m.keys), i, k), slices.Insert(slices.Clone(m.vals), i, Normal(v)))
}
