package value

import (
	"fmt"
	"hash/maphash"
	"slices"
	"strings"
	"sync"
)

// Shape is the set of the field names of a record. Records with the same names share
// one, so shapes can be compared as pointers.
type Shape struct {
	// names are sorted.
	names []string
	h     uint64
}

var shapes sync.Map // from the key to the *Shape

// ShapeOf returns the shape with these names, in any order.
func ShapeOf(names ...string) *Shape {
	names = slices.Clone(names)
	slices.Sort(names)
	names = slices.Compact(names)
	// A name can have any character, so they are quoted.
	key := fmt.Sprintf("%q", names)
	if s, ok := shapes.Load(key); ok {
		return s.(*Shape)
	}
	s, _ := shapes.LoadOrStore(key, &Shape{names, Mix(hashRecord, maphash.String(seed, key))})
	return s.(*Shape)
}

// Names returns the names in order. Do not change them.
func (s *Shape) Names() []string { return s.names }

// Index returns the place of a field, or -1.
func (s *Shape) Index(name string) int {
	// Records are small, and most names are the same string in memory.
	for i, n := range s.names {
		if n == name {
			return i
		}
	}
	return -1
}

// Record is a record.
type Record struct {
	shape *Shape
	vals  []Value
	h     uint64
}

// NewRecord returns a record, and takes vals over. They are in the order of the shape.
func NewRecord(shape *Shape, vals []Value) *Record {
	normalAll(vals)
	return &Record{shape, vals, hashAll(shape.h, vals)}
}

func (r *Record) Hash() uint64 { return r.h }
func (r *Record) String() string {
	var b strings.Builder
	b.WriteString("{ ")
	for i, n := range r.shape.names {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(n + ": " + r.vals[i].String())
	}
	b.WriteString(" }")
	return b.String()
}

// Shape returns the names of the fields.
func (r *Record) Shape() *Shape { return r.shape }

// Field returns the value of a field.
func (r *Record) Field(name string) Value {
	i := r.shape.Index(name)
	if i < 0 {
		Fail("QNT501", "Accessing a missing record field %s", name)
	}
	return r.vals[i]
}

// With returns the record with other values for fields that it has. It keeps neither
// slice.
func (r *Record) With(names []string, vals []Value) *Record {
	var out []Value
	for i, name := range names {
		at := r.shape.Index(name)
		if at < 0 {
			Fail("QNT501", "Called 'with' with a non-existent field %s", name)
		}
		if out == nil {
			if Equal(r.vals[at], vals[i]) {
				continue
			}
			out = slices.Clone(r.vals)
		}
		out[at] = vals[i]
	}
	if out == nil {
		return r
	}
	return NewRecord(r.shape, out)
}
