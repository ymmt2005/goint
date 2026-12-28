package search

import (
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// layout has the formulas of a problem with a bit or a mark. Each formula in the problem has no temporal operator, or is steady, or is a part.
type layout struct {
	formulas *terms
	problem  problem
	// parts have a free bit, and fixed have the same value in all nodes.
	parts, fixed []id
	// often are the formulas always(eventually(a)) and eventually(always(a)).
	often []id
	// numbers has the places in parts and often, and those of often come after all parts. For a fixed part, it is one of its own.
	numbers map[id]int
}

const isFixed = -1

func (t *terms) layout(p problem) *layout {
	l := &layout{formulas: t, problem: p, numbers: map[id]int{}}
	var insides []id
	for _, w := range p {
		// always(a) that should be true stays true, and eventually(a) that should be false stays false.
		if n := &t.list[w.term]; !n.steady && n.isPart() && w.value == (n.op == temporal.OpAlways) {
			l.fixed, l.numbers[w.term] = append(l.fixed, w.term), isFixed
			insides = append(insides, n.args[0])
		}
	}
	for _, w := range p {
		if n := &t.list[w.term]; !n.steady {
			insides = append(insides, w.term)
			continue
		}
		for _, i := range t.below([]id{w.term}, func(i id) bool { return t.list[i].isPart() }) {
			if t.list[i].isPart() && !slices.Contains(l.often, i) {
				l.often = append(l.often, i)
				insides = append(insides, t.inner(i))
			}
		}
	}
	for _, i := range t.below(insides, nil) {
		if t.list[i].isPart() && l.numbers[i] != isFixed {
			l.numbers[i] = len(l.parts)
			l.parts = append(l.parts, i)
		}
	}
	return l
}

// needs returns the numbers of the free bits and marks that a formula of the problem needs.
func (l *layout) needs(i id) (all []int) {
	in := []id{i}
	if l.formulas.list[i].steady {
		in = nil
		for _, i := range l.formulas.below([]id{i}, func(i id) bool { return l.formulas.list[i].isPart() }) {
			if l.formulas.list[i].isPart() {
				all, in = append(all, len(l.parts)+slices.Index(l.often, i)), append(in, l.formulas.inner(i))
			}
		}
	}
	for _, i := range l.formulas.below(in, nil) {
		if number, ok := l.numbers[i]; ok && number != isFixed {
			all = append(all, number)
		}
	}
	return all
}

// isPart reports whether a term begins with a temporal operator.
func (t *term) isPart() bool { return t.op == temporal.OpAlways || t.op == temporal.OpEventually }

// inner returns a of always(eventually(a)) and eventually(always(a)).
func (t *terms) inner(i id) id { return t.list[t.list[i].args[0]].args[0] }

// below returns all terms in some terms, each after its own parts. It does not look into those for which stop is true.
func (t *terms) below(in []id, stop func(id) bool) (all []id) {
	// A term has the number of this call if it was there already.
	t.calls++
	t.seen = append(t.seen, make([]int, max(0, len(t.list)-len(t.seen)))...)
	var visit func(i id)
	visit = func(i id) {
		if t.seen[i] == t.calls {
			return
		}
		t.seen[i] = t.calls
		if stop == nil || !stop(i) {
			for _, a := range t.list[i].args {
				visit(a)
			}
		}
		all = append(all, i)
	}
	for _, i := range in {
		visit(i)
	}
	return all
}

// nodes is the search for one problem.
type nodes struct {
	*searcher
	*layout
	// free is the number of free bits.
	free int
	// marks has the mark of each formula in often, by its number, and space a place for the value of each term.
	marks []uint64
	space values
	// root is the condition of the problem.
	root *condition
	// plans has what to do for components that somebody asked for, and planned says how much this is.
	plans   map[planKey]*plan
	planned int

	// class has the number of the class of each kind. Two kinds are in the same one if all conditions that matter are the same.
	class []uint32
	rules []rule

	// at has a number for each node while a search runs, and number those for the proof.
	at, number []uint32
	// found says whether there is a component with a loop that meets the condition. good has them, but not those with only one node.
	found bool
	good  []*component
	// fair has a node of each such component, and first the numbers of the components, if somebody wants to know them.
	fair  temporal.Set
	first []uint32
	// inside has the number of the component in good for each node.
	inside []uint32
}

// rule says where the steps of a class lead from the states with some bits: to those with the bits in ones and any of free.
type rule struct {
	marks      uint64
	ones, free uint32
	allowed    bool
}

// nodes prepares the search for one problem.
func (s *searcher) nodes(l *layout) (*nodes, error) {
	n := &nodes{searcher: s, layout: l, free: len(l.parts), plans: map[planKey]*plan{}, marks: make([]uint64, len(s.list)), space: make(values, len(s.list))}
	for i, o := range l.often {
		n.marks[o] = 1 << (n.free + i)
	}
	n.root = n.condition(1<<n.free-1, 0, slices.DeleteFunc(slices.Clone(l.problem), func(w want) bool { return !s.list[w.term].steady }))
	if err := n.compile(); err != nil {
		return nil, err
	}
	n.at = make([]uint32, s.graph.Len()<<n.free)
	return n, nil
}

// evaluator works out the values of some terms without recursion.
type evaluator struct {
	*terms
	graph *temporal.Graph
	// order has the terms, each of them after its parts. place has the place there, and args those of the parts.
	order []id
	place map[id]int
	args  [][]int
	// bit is the number of the bit, or -1. fixed says that a term is a fixed part.
	bit   []int
	value []bool
}

func (n *nodes) evaluator(in []id) *evaluator {
	stop := func(i id) bool { _, ok := n.numbers[i]; return ok }
	e := &evaluator{terms: n.terms, graph: n.graph, order: n.below(in, stop), place: map[id]int{}}
	e.value = make([]bool, len(e.order))
	for at, i := range e.order {
		e.place[i] = at
		var args []int
		bit := -1
		if number, ok := n.numbers[i]; !ok {
			for _, a := range n.list[i].args {
				args = append(args, e.place[a])
			}
		} else if number != isFixed {
			bit = number
		}
		e.args, e.bit = append(e.args, args), append(e.bit, bit)
	}
	return e
}

// run finds the values of all terms for a kind of steps from a state with some bits.
func (e *evaluator) run(kind, bits uint32) {
	conditions := e.graph.True[kind]
	for at, i := range e.order {
		t := &e.list[i]
		v := false
		switch t.op {
		case temporal.OpCond:
			v = conditions.Has(t.cond)
		case temporal.OpNot:
			v = !e.value[e.args[at][0]]
		case temporal.OpAnd, temporal.OpOr:
			v = t.op == temporal.OpAnd
			for _, a := range e.args[at] {
				if e.value[a] != v {
					v = !v
					break
				}
			}
		default:
			if b := e.bit[at]; b >= 0 {
				v = bits>>b&1 != 0
			} else {
				v = t.op == temporal.OpAlways
			}
		}
		e.value[at] = v
	}
}

func (e *evaluator) of(i id) bool { return e.value[e.place[i]] }

// compile makes the rules of all classes.
func (n *nodes) compile() error {
	var in []id
	for _, i := range slices.Concat(n.parts, n.fixed) {
		in = append(in, n.list[i].args[0])
	}
	for _, i := range n.often {
		in = append(in, n.inner(i))
	}
	e := n.evaluator(in)
	var conditions []int
	for _, i := range e.order {
		if t := &n.list[i]; t.op == temporal.OpCond {
			conditions = append(conditions, t.cond)
		}
	}
	var classes []uint32
	numbers := map[string]uint32{}
	key := make([]byte, len(conditions))
	for kind, set := range n.graph.True {
		if err := n.tick(1 + len(conditions)); err != nil {
			return err
		}
		for i, c := range conditions {
			key[i] = 0
			if set.Has(c) {
				key[i] = 1
			}
		}
		class, ok := numbers[string(key)]
		if !ok {
			class = uint32(len(classes))
			numbers[string(key)], classes = class, append(classes, uint32(kind))
		}
		n.class = append(n.class, class)
	}
	if len(classes)<<n.free > maxRules {
		return fmt.Errorf("%w: it has %d different steps and needs %d bits", temporal.ErrTooLarge, len(classes), n.free)
	}

	n.rules = make([]rule, len(classes)<<n.free)
	for class, kind := range classes {
		for bits := range uint32(1) << n.free {
			if err := n.tick(1 + len(e.order)); err != nil {
				return err
			}
			e.run(kind, bits)
			n.rules[uint32(class)<<n.free|bits] = n.rule(bits, e)
		}
	}
	return nil
}

// rule returns the one for some bits. e has the values of the terms.
func (n *nodes) rule(bits uint32, e *evaluator) rule {
	for _, p := range n.fixed {
		if t := &n.list[p]; e.of(t.args[0]) != (t.op == temporal.OpAlways) {
			return rule{}
		}
	}
	r := rule{allowed: true}
	for i, p := range n.parts {
		// An eventually is an always with everything the other way round.
		flip := n.list[p].op == temporal.OpEventually
		a, bit := e.of(n.list[p].args[0]) != flip, (bits>>i&1 != 0) != flip
		if !a || bit {
			r.marks |= 1 << i
		}
		var next bool
		switch {
		case bit && !a:
			return rule{}
		case bit:
			next = true
		case !a:
			// This says nothing about the rest.
			r.free |= 1 << i
			continue
		}
		if next != flip {
			r.ones |= 1 << i
		}
	}
	for i, o := range n.often {
		if e.of(n.inner(o)) == (n.list[o].op == temporal.OpAlways) {
			r.marks |= 1 << (n.free + i)
		}
	}
	return r
}

// steps calls f for each step from a node that has none of some marks, until f returns false.
func (n *nodes) steps(node uint32, without uint64, f func(to uint32, marks uint64) bool) error {
	state, bits := node>>n.free, node&(1<<n.free-1)
	to, kinds := n.graph.Steps(state)
	for i := -1; i < len(to); i++ {
		next, kind := state, n.graph.Stay[state]
		if i >= 0 {
			if next, kind = to[i], kinds[i]; next == state {
				continue
			}
		}
		r := &n.rules[n.class[kind]<<n.free|bits]
		if !r.allowed || r.marks&without != 0 {
			if err := n.tick(1); err != nil {
				return err
			}
			continue
		}
		for sub := uint32(0); ; {
			if err := n.tick(1); err != nil {
				return err
			}
			if !f(next<<n.free|r.ones|sub, r.marks) {
				return nil
			}
			if sub = (sub - r.free) & r.free; sub == 0 {
				break
			}
		}
	}
	return nil
}

// starts calls f for each start.
func (n *nodes) starts(f func(node uint32) error) error {
	var must, ones uint32
	var plain []want
	var in []id
	for _, w := range n.problem {
		if number, part := n.numbers[w.term]; part && number != isFixed {
			must |= 1 << number
			if w.value {
				ones |= 1 << number
			}
		} else if !n.list[w.term].temporal {
			plain, in = append(plain, w), append(in, w.term)
		}
	}
	e := n.evaluator(in)
	free := uint32(1)<<n.free - 1 - must
	for _, s := range n.graph.Initial {
		if err := n.tick(1 + len(e.order)); err != nil {
			return err
		}
		e.run(n.graph.Stay[s], 0)
		if slices.ContainsFunc(plain, func(w want) bool { return e.of(w.term) != w.value }) {
			continue
		}
		for sub := uint32(0); ; {
			if err := f(s<<n.free | ones | sub); err != nil {
				return err
			}
			if sub = (sub - free) & free; sub == 0 {
				break
			}
		}
	}
	return nil
}
