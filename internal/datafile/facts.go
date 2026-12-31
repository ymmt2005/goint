package datafile

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"sync"

	"github.com/ymmt2005/goint/internal/value"
)

// eachFact takes a value apart into facts, each about one small part of it. Two values have the same fact if and only if this part is the same in both. manual/src/data-files.md has the rules.
//
// The text of a value can stand for it: a string cannot have a quote in it, since Quint has no way to write one, and no operator makes strings.
func eachFact(at string, v value.Value, yield func(fact string)) {
	size := func(n int) { yield(at + ".size() = " + strconv.Itoa(n)) }
	switch v := v.(type) {
	case *value.Record:
		for _, name := range v.Shape().Names() {
			eachFact(at+"."+name, v.Field(name), yield)
		}
	case *value.Tuple:
		for i, e := range v.Elems() {
			eachFact(at+"._"+strconv.Itoa(i+1), e, yield)
		}
	case *value.Variant:
		yield(at + " is " + v.Tag())
		if !value.Equal(v.Value(), value.Unit) {
			eachFact(at+"."+v.Tag(), v.Value(), yield)
		}
	case *value.List:
		size(len(v.Elems()))
		for i, e := range v.Elems() {
			eachFact(at+"["+strconv.Itoa(i)+"]", e, yield)
		}
	case value.Set:
		elems := v.Finite().Elems()
		size(len(elems))
		for _, e := range elems {
			yield(at + " has " + e.String())
		}
	case *value.Map:
		size(v.Len())
		for _, k := range v.Keys().Elems() {
			yield(at + " has the key " + k.String())
			eachFact(at+".get("+k.String()+")", v.Get(k), yield)
		}
	default:
		yield(at + " = " + v.String())
	}
}

// facts gives a number to each fact. Several workers use it, so the numbers depend on chance, and nothing else may depend on them.
type facts struct {
	mu      sync.Mutex
	numbers map[string]uint32
	// of has how many facts there are for each source, which is a variable or something in the data of a step.
	of map[string]int
}

// always is a fact of each step.
const always = 0

func newFacts() *facts { return &facts{numbers: map[string]uint32{"": always}, of: map[string]int{}} }

// add appends the numbers of the facts of a value to a list. at is what the facts say it is. look returns an error if goint must stop: a value that needs little memory can have many facts, since equal parts of it are there once.
func (f *facts) add(look func() error, to []uint32, source, at string, v value.Value) (_ []uint32, err error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	defer func() {
		switch e := recover().(type) {
		case nil:
		case stopped:
			err = e.err
		default:
			panic(e)
		}
	}()
	eachFact(at, v, func(fact string) {
		if err := look(); err != nil {
			panic(stopped{err})
		}
		n, ok := f.numbers[fact]
		if !ok {
			n = uint32(len(f.numbers))
			f.numbers[fact] = n
			f.of[source]++
		}
		to = append(to, n)
	})
	return to, nil
}

// most returns the sources with the most facts, with how many they have.
func (f *facts) most() (out []string) {
	names := slices.SortedFunc(maps.Keys(f.of), func(a, b string) int { return cmp.Or(cmp.Compare(f.of[b], f.of[a]), cmp.Compare(a, b)) })
	for _, name := range names[:min(3, len(names))] {
		out = append(out, fmt.Sprintf("%s (%d)", name, f.of[name]))
	}
	return out
}
