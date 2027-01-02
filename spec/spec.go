// Package spec is a throwaway for the experiment with models in Go, see docs/gointml.md. It is not what goint would have.
//
// It runs a model as compiled Go, with package modeltest or in a test that calls the model itself. It refuses nothing that the document refuses, does not notice a number that does not fit, and is slow.
package spec

import (
	"cmp"
	"fmt"
	"iter"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"sync"
)

// List is a list as a value: a copy shares nothing with it. Its zero value is the empty list, and == compares the elements: there is one cell for each list.
type List[T comparable] struct{ last *cell[T] }

type cell[T comparable] struct {
	before *cell[T]
	elem   T
}

type cellKey[T comparable] struct {
	before *cell[T]
	elem   T
}

var cells sync.Map

func ListOf[T comparable](elems ...T) List[T] { return List[T]{}.plus(elems...) }

func (l List[T]) plus(elems ...T) List[T] {
	for _, e := range elems {
		k := cellKey[T]{l.last, e}
		c, ok := cells.Load(k)
		if !ok {
			c, _ = cells.LoadOrStore(k, &cell[T]{before: l.last, elem: e})
		}
		l.last = c.(*cell[T])
	}
	return l
}

// Append puts elements at the end of the list l. Copies of l stay as they are.
func (l *List[T]) Append(elems ...T) { *l = l.plus(elems...) }

// Set changes one element.
func (l *List[T]) Set(i int, x T) { s := l.slice(); s[i] = x; *l = ListOf(s...) }

func (l List[T]) slice() (out []T) {
	for c := l.last; c != nil; c = c.before {
		out = append(out, c.elem)
	}
	slices.Reverse(out)
	return out
}

func (l List[T]) Len() (n int) {
	for c := l.last; c != nil; c = c.before {
		n++
	}
	return n
}
func (l List[T]) At(i int) T               { return l.slice()[i] }
func (l List[T]) All() iter.Seq2[int, T]   { return slices.All(l.slice()) }
func (l List[T]) Slice(i, j int) List[T]   { s := l.slice(); return ListOf(s[i:j:len(s)]...) }
func (l List[T]) Concat(m List[T]) List[T] { return l.plus(m.slice()...) }
func (l List[T]) String() string           { return fmt.Sprint(l.slice()) }

// Map is a map as a value: a copy shares nothing with it. At returns the zero value for a key that is not there, as in Go.
type Map[K, V comparable] struct{ l List[entry[K, V]] }

// MapOf has the entries of a literal of a map of Go.
func MapOf[K, V comparable](entries map[K]V) (m Map[K, V]) {
	for k, v := range entries {
		m.Set(k, v)
	}
	return m
}

type entry[K, V comparable] struct {
	key   K
	value V
}

func (m Map[K, V]) At(k K) (v V) {
	for c := m.l.last; c != nil; c = c.before {
		if c.elem.key == k {
			return c.elem.value
		}
	}
	return v
}

// Set gives the key k the value v. Copies of m stay as they are.
func (m *Map[K, V]) Set(k K, v V) {
	m.Delete(k)
	m.l = ListOf(sorted(append(m.l.slice(), entry[K, V]{k, v}))...)
}

func (m *Map[K, V]) Delete(k K) {
	m.l = ListOf(slices.DeleteFunc(m.l.slice(), func(e entry[K, V]) bool { return e.key == k })...)
}

// Has says whether the map has a key.
func (m Map[K, V]) Has(k K) bool { return m.Keys().Has(k) }

func (m Map[K, V]) Keys() Set[K] {
	var ks []K
	for _, e := range m.l.slice() {
		ks = append(ks, e.key)
	}
	return SetOf(ks...)
}
func (m Map[K, V]) String() string { return fmt.Sprint(m.l) }

// Set is a set as a value: a copy shares nothing with it. Its zero value is the empty set.
type Set[T comparable] struct{ l List[T] }

func SetOf[T comparable](elems ...T) Set[T] { return Set[T]{ListOf(sorted(elems)...)} }

// sorted returns the elements once each, in the order of values that proofs/Goint/Model/Value.lean defines.
func sorted[T comparable](elems []T) []T {
	elems = slices.SortedFunc(slices.Values(elems), func(a, b T) int { return order(reflect.ValueOf(&a).Elem(), reflect.ValueOf(&b).Elem()) })
	return slices.Compact(elems)
}

func order(a, b reflect.Value) int {
	switch a.Kind() {
	case reflect.Bool:
		if a.Bool() == b.Bool() {
			return 0
		} else if b.Bool() {
			return -1
		}
		return 1
	case reflect.Int:
		return cmp.Compare(a.Int(), b.Int())
	case reflect.String:
		return strings.Compare(a.String(), b.String())
	case reflect.Struct:
		for i := range a.NumField() {
			if c := order(a.Field(i), b.Field(i)); c != 0 {
				return c
			}
		}
		return 0
	case reflect.Interface:
		if a.IsNil() || b.IsNil() {
			return cmp.Compare(size(!a.IsNil()), size(!b.IsNil()))
		}
		if c := strings.Compare(a.Elem().Type().Name(), b.Elem().Type().Name()); c != 0 {
			return c
		}
		return order(a.Elem(), b.Elem())
	case reflect.Pointer: // the cells of a list, a set or a map
		if a.Pointer() == b.Pointer() {
			return 0
		}
		return slices.CompareFunc(elements(a), elements(b), order)
	}
	panic("a model has no " + a.Type().String())
}

func size(b bool) int {
	if b {
		return 1
	}
	return 0
}

func elements(c reflect.Value) (out []reflect.Value) {
	for ; !c.IsNil(); c = c.Elem().Field(0) {
		out = append(out, c.Elem().Field(1))
	}
	slices.Reverse(out)
	return out
}

func Below(n int) Set[int] {
	s := Set[int]{}
	for i := range n {
		s.l.Append(i)
	}
	return SetOf(s.list()...)
}

func (s Set[T]) Has(x T) bool {
	for c := s.l.last; c != nil; c = c.before {
		if c.elem == x {
			return true
		}
	}
	return false
}
func (s Set[T]) Len() int { return s.l.Len() }

// Add puts x into the set s. Copies of s stay as they are.
func (s *Set[T]) Add(x T)                  { *s = SetOf(append(s.list(), x)...) }
func (s Set[T]) Union(t Set[T]) Set[T]     { return SetOf(append(s.list(), t.list()...)...) }
func (s Set[T]) Intersect(t Set[T]) Set[T] { return Filter(s, t.Has) }
func (s Set[T]) SubsetOf(t Set[T]) bool    { return ForAll(s, t.Has) }
func (s Set[T]) Minus(t Set[T]) Set[T]     { return Filter(s, func(x T) bool { return !t.Has(x) }) }
func (s *Set[T]) Remove(x T)               { *s = Filter(*s, func(y T) bool { return y != x }) }
func (s Set[T]) All() iter.Seq[T]          { return slices.Values(s.list()) }
func (s Set[T]) String() string            { return fmt.Sprint(s.l) }
func (s Set[T]) list() []T                 { return s.l.slice() }

func ForAll[T comparable](s Set[T], f func(T) bool) bool { return Filter(s, f).Len() == s.Len() }
func Exists[T comparable](s Set[T], f func(T) bool) bool { return Filter(s, f).Len() > 0 }
func Filter[T comparable](s Set[T], f func(T) bool) Set[T] {
	// The order stays.
	return Set[T]{ListOf(slices.DeleteFunc(s.list(), func(x T) bool { return !f(x) })...)}
}

// Apply returns all results of f.
func Apply[T, U comparable](s Set[T], f func(T) U) Set[U] {
	var out []U
	for _, x := range s.list() {
		out = append(out, f(x))
	}
	return SetOf(out...)
}

// What follows makes the choices.

// Settings are those of the model, and Actions has the names of the actions that Step or another action calls. Package modeltest puts them here.
var (
	Settings any
	Actions  []string
)

// stop is the reason why a way ends.
type stop string

func (s stop) Error() string { return string(s) }

const (
	// Refused is what RefuseIf panics with.
	Refused    stop = "the model refuses this call"
	impossible stop = "spec.Require is false, so this cannot happen"
)

var (
	// exploring is whether Ways follows all choices. A test of a model calls its functions without that.
	exploring   bool
	path, sizes []int
	at          int
	last        *Call
	marks       []Mark
)

// Call is a call of an action by Step.
type Call struct {
	Name    string
	Args    []any
	Refused bool
	// Answers has what the action returns.
	Answers []any
}

func choose(n int) int {
	if !exploring {
		panic("a test of a model cannot call what chooses with spec.OneOf or spec.Any")
	}
	if n == 0 {
		panic(impossible)
	}
	if at == len(path) {
		path, sizes = append(path, 0), append(sizes, n)
	}
	at++
	return path[at-1]
}

func OneOf[T comparable](s Set[T]) T { return s.list()[choose(s.Len())] }
func Any(ways ...func())             { ways[choose(len(ways))]() }

// Require is for Step: it says what the world cannot do or know.
func Require(ok bool) {
	if !ok {
		panic(impossible)
	}
}

// RefuseIf is for an action: it says what the system refuses.
func RefuseIf(c bool) {
	if c {
		panic(Refused)
	}
}

// Mark is what StrongFair or WeakFair says about a way through Step. Two calls in the source are two different marks, also with the same values.
type Mark struct {
	at     uintptr
	Strong bool
	Of     List[any]
}

// StrongFair is for Step: if this step is possible again and again, it happens again and again. That is so for each value of its arguments.
//
//go:noinline
func StrongFair(of ...any) { mark(true, of) }

// WeakFair is for Step: if this step is possible all the time, it happens again and again. That is so for each value of its arguments.
//
//go:noinline
func WeakFair(of ...any) { mark(false, of) }

func mark(strong bool, of []any) {
	// The compiler gives two calls on one line the same place if it puts the code of the callers into Step, so they have go:noinline.
	at, _, _, _ := runtime.Caller(2)
	marks = append(marks, Mark{at, strong, ListOf(of...)})
}

// Marks has the marks of the way that Ways has just tried.
func Marks() []Mark { return slices.Clone(marks) }

// Temporal says what must happen in the end. Its functions look at the state at any later time.
type Temporal struct {
	// All has the parts of a ForEach. They must all be true.
	All []Temporal
	// If is nil for EventuallyAlways.
	If, Then func() bool
}

// EventuallyAlways: from some time on, f is true forever.
func EventuallyAlways(f func() bool) Temporal { return Temporal{Then: f} }

// LeadsTo: whenever p is true, q is true at that time or later.
func LeadsTo(p, q func() bool) Temporal { return Temporal{If: p, Then: q} }

// ForEach wants a property for each element of a set.
func ForEach[T comparable](s Set[T], f func(T) Temporal) Temporal {
	t := Temporal{All: []Temporal{}}
	for x := range s.All() {
		t.All = append(t.All, f(x))
	}
	return t
}

var observing, observed bool

// MustObserve is for a method of its own: it says what some state must reach. If a test calls the method itself, its state must be one of these.
func MustObserve(c bool) {
	if observing {
		observed = c
	} else if !c {
		panic("the state does not have this observation")
	}
}

// Observes asks whether the state of an observation is one that it must reach.
func Observes(observation func()) bool {
	observing, observed = true, false
	defer func() { observing = false }()
	observation()
	return observed
}

// CallWith calls a function with arguments, of which those for interfaces can be nil.
func CallWith(f reflect.Value, args []any) []reflect.Value {
	in := make([]reflect.Value, len(args))
	for i, a := range args {
		in[i] = reflect.New(f.Type().In(i)).Elem()
		if a != nil {
			in[i].Set(reflect.ValueOf(a))
		}
	}
	return f.Call(in)
}

// Do stands for a call of an action in Step.
func Do(name string, action any, args ...any) {
	last = &Call{Name: name, Args: args, Refused: true}
	for _, out := range CallWith(reflect.ValueOf(action), args) {
		last.Answers = append(last.Answers, out.Interface())
	}
	last.Refused = false
}

// Ways runs f once for each way through it, and then calls done. The call is nil if f has made none with Do.
func Ways(f func(), done func(c *Call, possible bool)) {
	path, sizes, exploring = nil, nil, true
	defer func() { exploring = false }()
	for {
		at, last, marks = 0, nil, nil
		done(last0(f))
		for len(path) > 0 && path[len(path)-1] == sizes[len(path)-1]-1 {
			path, sizes = path[:len(path)-1], sizes[:len(path)-1]
		}
		if len(path) == 0 {
			return
		}
		path[len(path)-1]++
	}
}

func last0(f func()) (c *Call, possible bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(stop); !ok {
				panic(r)
			}
			c, possible = last, false
		}
	}()
	f()
	return last, true
}
