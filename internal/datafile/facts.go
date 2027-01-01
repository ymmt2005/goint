package datafile

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strconv"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/exec"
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

// facts has the facts of all parts of the steps of a graph. Each has a number: those of the calls and of the states after a step come before those of the states before a step. Otherwise, the numbers depend on chance, so nothing else may
// depend on them.
type facts struct {
	numbers map[string]uint32
	// source has for each fact the variable, the name of the data of a step, or the comment that it comes from.
	source []string
	// lists has the numbers of the facts for each part: those of a variable before the step, those of a variable after it, and those of the call. The second index is the number of the value or the call.
	lists [][][]uint32
}

// part is a part of a step, and its value.
type part struct{ which, value uint32 }

// always is a fact of each step.
const always = 0

func (f *facts) list(p part) []uint32 { return f.lists[p.which][p.value] }

func emptyFacts(variables int) *facts {
	return &facts{numbers: map[string]uint32{"": always}, source: []string{""}, lists: make([][][]uint32, 2*variables+1)}
}

// fill takes the value of a part apart, unless that has happened before.
func (f *facts) fill(l *looks, p part, source, at string, v value.Value) (err error) {
	lists := &f.lists[p.which]
	if more := int(p.value) + 1 - len(*lists); more > 0 {
		*lists = append(*lists, make([][]uint32, more)...)
	}
	if (*lists)[p.value] == nil {
		(*lists)[p.value], err = f.add(l, nil, source, at, v)
	}
	return err
}

// fillCall is fill for a call: its data, the reasons to refuse it, and its answer.
func (f *facts) fillCall(l *looks, number uint32, c exec.Call) (err error) {
	lists := &f.lists[len(f.lists)-1]
	if more := int(number) + 1 - len(*lists); more > 0 {
		*lists = append(*lists, make([][]uint32, more)...)
	}
	if (*lists)[number] != nil {
		return nil
	}
	facts := []uint32{always}
	for _, a := range c.Data {
		if facts, err = f.add(l, facts, a.Name, "("+a.Name+")", a.Value); err != nil {
			return err
		}
	}
	// Neither a variable nor the data can have these names.
	if c.Refused != nil {
		var reasons []value.Value
		for _, r := range c.Refused {
			reasons = append(reasons, value.NewStr(r))
		}
		if facts, err = f.add(l, facts, "//goint:refuses", "//goint:refuses", value.NewSet(reasons...)); err != nil {
			return err
		}
	}
	if c.Answer != nil {
		if facts, err = f.add(l, facts, "//goint:answer", "//goint:answer", c.Answer); err != nil {
			return err
		}
	}
	(*lists)[number] = facts
	return nil
}

// newFacts takes everything apart that the steps of a graph have. before and after are the variables with facts about the state before and after a step.
func newFacts(stop func() error, g *check.Graph, names []string, before, after []int) (*facts, error) {
	f := emptyFacts(len(names))
	l := looks{stop: stop}
	for i, c := range g.Calls {
		if err := f.fillCall(&l, uint32(i), c); err != nil {
			return nil, err
		}
	}
	// The start and the ends of the graph can have large values that no step has, so this goes from the states to the values.
	starts, ends := make([]bool, g.Len()), make([]bool, g.Len())
	for state := range starts {
		if err := l.look(); err != nil {
			return nil, err
		}
		next := g.Next(uint32(state))
		starts[state] = len(next) > 0
		for _, to := range next {
			ends[to] = true
		}
	}
	values := func(which, v int, at string, has []bool) error {
		for state, ok := range has {
			if err := l.look(); err != nil {
				return err
			}
			if !ok {
				continue
			}
			x, n := g.Value(uint32(state), v)
			if err := f.fill(&l, part{uint32(which), n}, names[v], at, x); err != nil {
				return err
			}
		}
		return nil
	}
	for _, v := range after {
		if err := values(len(names)+v, v, names[v]+"'", ends); err != nil {
			return nil, err
		}
	}
	for _, v := range before {
		if err := values(v, v, names[v], starts); err != nil {
			return nil, err
		}
	}
	return f, nil
}

// add appends the numbers of the facts of a value to a list. at is what the facts say it is. It returns an error if goint must stop: a value that needs little memory can have many facts, since equal
// parts of it are there once.
func (f *facts) add(l *looks, to []uint32, source, at string, v value.Value) (_ []uint32, err error) {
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
		if err := l.look(); err != nil {
			panic(stopped{err})
		}
		n, ok := f.numbers[fact]
		if !ok {
			n = uint32(len(f.numbers))
			f.numbers[fact] = n
			f.source = append(f.source, source)
		}
		to = append(to, n)
	})
	return to, nil
}

// most returns the sources with the most facts, with how many they have.
func (f *facts) most() (out []string) {
	of := map[string]int{}
	for _, name := range f.source[always+1:] {
		of[name]++
	}
	names := slices.SortedFunc(maps.Keys(of), func(a, b string) int { return cmp.Or(cmp.Compare(of[b], of[a]), cmp.Compare(a, b)) })
	for _, name := range names[:min(3, len(names))] {
		out = append(out, fmt.Sprintf("%s (%d)", name, of[name]))
	}
	return out
}

// sides returns the variables with facts about the state before a step, and those with facts about the state after it.
func sides(reads []bool) (before, after []int) {
	for v, reads := range reads {
		if reads {
			before = append(before, v)
		} else {
			// No step depends on the value before. That after a step says something about the step.
			after = append(after, v)
		}
	}
	return before, after
}

// pairs calls yield for each pair of facts of a combination.
func (f *facts) pairs(l *looks, q combination, yield func(pair)) error {
	xs, ys := f.list(q.a), f.list(q.b)
	for i, x := range xs {
		zs := ys
		if q.a == q.b {
			zs = ys[i:]
		}
		for _, y := range zs {
			if err := l.look(); err != nil {
				return err
			}
			yield(pair{q.action, min(x, y), max(x, y)})
		}
	}
	return nil
}
