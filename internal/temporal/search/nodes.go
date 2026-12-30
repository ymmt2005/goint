package search

import (
	"encoding/binary"
	"fmt"
	"maps"
	"math"
	mathbits "math/bits"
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
	// numbers has the places in parts. For a fixed part, it is one of its own.
	numbers map[id]int
}

const isFixed = -1

func (t *terms) layout(p problem) *layout {
	l := &layout{formulas: t, problem: p, numbers: map[id]int{}}
	var insides []id
	seen := map[id]bool{}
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
			if t.list[i].isPart() && !seen[i] {
				seen[i] = true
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

// needs returns the numbers of the free bits that a formula of the problem needs.
func (l *layout) needs(i id) (all []int) {
	in := []id{i}
	if l.formulas.list[i].steady {
		in = nil
		for _, i := range l.formulas.below([]id{i}, func(i id) bool { return l.formulas.list[i].isPart() }) {
			if l.formulas.list[i].isPart() {
				in = append(in, l.formulas.inner(i))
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
	// marks has the number of the mark of each formula in often, by the number of its term, and space a place for the value of each term.
	marks []int
	space values
	// words is how many words a set of marks has. is, may, some, all and key are space that is used again and again.
	words              int
	is, may, some, all temporal.Set
	key                []byte
	// root is the condition of the problem.
	root *condition
	// conditions is how many of them there were. plans has what to do for components that somebody asked for, and planned says how much this is.
	conditions uint64
	plans      map[string]*plan
	planned    int

	// class has the number of the class of each kind. Two kinds are in the same one if all conditions that matter are the same.
	class []uint32
	rules []rule
	// filters is how many of them there were, and components how many of these. 32 bits are not enough for any of these counters: a search can come to the same rule after exactly 2^32 components, since it does similar things again and again.
	filters, components uint64
	// every lets all steps through.
	every filter
	// sets has the marks of each rule, one after the other. With many fair actions, almost every step has another set, but these take only a small part of the memory. We have tried to keep only the unusual marks, to keep each different word once, a succinct form, and a Bloom filter in front. None was faster.
	sets []uint64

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
	ones, free uint32
	// filter is the last filter that somebody asked about, and passes the answer. component is the last component that has got the marks. So a search that goes through millions of steps looks at the marks only once for each rule and question.
	filter, component uint64
	allowed, passes   bool
}

// filter lets only steps through that have none of some marks.
type filter struct {
	number  uint64
	without temporal.Set
}

func (n *nodes) filter(without temporal.Set) filter {
	n.filters++
	return filter{n.filters, without}
}

// passes reports whether there are steps with a rule that a filter lets through.
func (n *nodes) passes(f *filter, rule uint32) bool {
	r := &n.rules[rule]
	if r.filter != f.number {
		n.work += n.words
		r.filter, r.passes = f.number, r.allowed && !n.marksOf(rule).Meets(f.without)
	}
	return r.passes
}

// nodes prepares the search for one problem.
func (s *searcher) nodes(l *layout) (*nodes, error) {
	n := &nodes{searcher: s, layout: l, free: len(l.parts), plans: map[string]*plan{}, marks: make([]int, len(s.list)), space: make(values, len(s.list))}
	for i, o := range l.often {
		n.marks[o] = n.free + i
	}
	n.is, n.may, n.some, n.all = n.newMarks(), n.newMarks(), n.newMarks(), n.newMarks()
	n.words = len(n.is)
	yes := n.newMarks()
	for i := range n.free {
		yes.Add(i)
	}
	n.every = n.filter(nil)
	n.root = n.condition(yes, n.newMarks(), slices.DeleteFunc(slices.Clone(l.problem), func(w want) bool { return !s.list[w.term].steady }))
	if err := n.compile(); err != nil {
		return nil, err
	}
	all := s.graph.Len() << n.free
	if err := s.stop.Room(4 * all); err != nil {
		return nil, err
	}
	n.at = make([]uint32, all)
	return n, nil
}

// newMarks returns an empty set of marks.
func (n *nodes) newMarks() temporal.Set {
	return temporal.NewSet(max(1, n.free+len(n.often)))
}

// marksOf returns the marks of a rule.
func (n *nodes) marksOf(rule uint32) temporal.Set {
	return n.sets[int(rule)*n.words:][:n.words]
}

// lanes is how many kinds of steps an evaluator looks at together. Each has a bit in a word.
const lanes = 64

// block has a word for each of 64 things, with a bit for each of 64 others.
type block [lanes]uint64

// turn exchanges the two: bit j of word i goes to bit i of word j. It exchanges two halves of the block, then the quarters in each, and so on.
func (b *block) turn() {
	low := uint64(1<<32 - 1)
	for size := 32; size > 0; size, low = size/2, low^low<<(size/2) {
		for i := 0; i < lanes; i = (i + size + 1) &^ size {
			other := (b[i]>>size ^ b[i+size]) & low
			b[i] ^= other << size
			b[i+size] ^= other
		}
	}
}

// evaluator works out the values of some terms without recursion, for several kinds of steps at once.
type evaluator struct {
	*searcher
	// order has the terms, each of them after its parts. place has the place there, and args those of the parts.
	order []id
	place map[id]int
	args  [][]int
	// bit is the number of the bit, or -1.
	bit []int
	// value has a bit for each kind. The conditions get theirs from load, and all others from run.
	value []uint64
	// conditions has the places of the conditions, by the words of a set.
	conditions map[int][]int
	// loaded is how many of these places there are.
	loaded int
}

func (n *nodes) evaluator(in []id) *evaluator {
	stop := func(i id) bool { _, ok := n.numbers[i]; return ok }
	e := &evaluator{searcher: n.searcher, order: n.below(in, stop), place: map[id]int{}, conditions: map[int][]int{}}
	e.value = make([]uint64, len(e.order))
	for at, i := range e.order {
		e.place[i] = at
		if t := &n.list[i]; t.op == temporal.OpCond {
			e.conditions[t.cond/64] = append(e.conditions[t.cond/64], at)
			e.loaded++
		}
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

// everywhere returns a value that is the same for all kinds.
func everywhere(v bool) uint64 {
	if v {
		return math.MaxUint64
	}
	return 0
}

// load finds the values of the conditions for some kinds of steps, not more than lanes. A turn is the same work for one kind as for all lanes, so give it as many as you can.
func (e *evaluator) load(kinds ...uint32) error {
	// All at once, since the words come in any order, and the count must always be the same.
	if err := e.tick(lanes*len(e.conditions) + e.loaded); err != nil {
		return err
	}
	for word, places := range e.conditions {
		var b block
		for lane, kind := range kinds {
			b[lane] = e.graph.True[kind][word]
		}
		b.turn()
		for _, at := range places {
			e.value[at] = b[e.list[e.order[at]].cond%64]
		}
	}
	return nil
}

// run finds the values of all other terms for steps from a state with some bits.
func (e *evaluator) run(bits uint32) error {
	if err := e.tick(1 + len(e.order)); err != nil {
		return err
	}
	for at, i := range e.order {
		t := &e.list[i]
		var v uint64
		switch t.op {
		case temporal.OpCond:
			continue
		case temporal.OpNot:
			v = ^e.value[e.args[at][0]]
		case temporal.OpAnd:
			v = everywhere(true)
			for _, a := range e.args[at] {
				v &= e.value[a]
			}
		case temporal.OpOr:
			for _, a := range e.args[at] {
				v |= e.value[a]
			}
		default:
			if b := e.bit[at]; b >= 0 {
				v = everywhere(bits>>b&1 != 0)
			} else {
				v = everywhere(t.op == temporal.OpAlways)
			}
		}
		e.value[at] = v
	}
	return nil
}

// of returns the value of a term for all kinds. If a kind has none, its bit can be anything.
func (e *evaluator) of(i id) uint64 { return e.value[e.place[i]] }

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
	// matter has the conditions that matter, by the words of a set.
	matter := map[int]uint64{}
	for word, places := range e.conditions {
		for _, at := range places {
			matter[word] |= 1 << (n.list[e.order[at]].cond % 64)
		}
	}
	words := slices.Sorted(maps.Keys(matter))
	if err := n.stop.Room(4 * len(n.graph.True)); err != nil {
		return err
	}
	n.class = make([]uint32, 0, len(n.graph.True))
	var classes []uint32
	numbers := map[string]uint32{}
	var key []byte
	for kind, set := range n.graph.True {
		if err := n.tick(1 + len(words)); err != nil {
			return err
		}
		key = key[:0]
		for _, w := range words {
			key = binary.LittleEndian.AppendUint64(key, set[w]&matter[w])
		}
		class, ok := numbers[string(key)]
		if !ok {
			class = uint32(len(classes))
			numbers[string(key)] = class
			var err error
			if classes, err = temporal.Append(n.stop, classes, uint32(kind)); err != nil {
				return err
			}
		}
		n.class = append(n.class, class)
	}
	rules := len(classes) << n.free
	if rules*(ruleWords+n.words) > n.limits.table {
		return fmt.Errorf("%w: it has %d different steps and needs %d bits and %d marks", temporal.ErrTooLarge, len(classes), n.free, n.free+len(n.often))
	}

	if err := n.stop.Room(8 * rules * ruleWords); err != nil {
		return err
	}
	n.rules = make([]rule, rules)
	if err := n.stop.Room(8 * rules * n.words); err != nil {
		return err
	}
	n.sets = make([]uint64, rules*n.words)
	marks := make([]block, n.words)
	for first := uint32(0); int(first) < len(classes); first += lanes {
		some := classes[first:min(int(first)+lanes, len(classes))]
		if err := e.load(some...); err != nil {
			return err
		}
		for bits := range uint32(1) << n.free {
			if err := e.run(bits); err != nil {
				return err
			}
			if err := n.tick(lanes * n.words); err != nil {
				return err
			}
			n.compileRules(first, len(some), bits, e, marks)
		}
	}
	return nil
}

// compileRules makes the rules of some classes for some bits. e has the values of the terms, and marks is a place for a word for each mark.
func (n *nodes) compileRules(first uint32, count int, bits uint32, e *evaluator, marks []block) {
	// each calls f for the rules of the classes that have a bit in a word.
	each := func(in uint64, f func(rule uint32)) {
		for in &= math.MaxUint64 >> (lanes - count); in != 0; in &= in - 1 {
			f((first+uint32(mathbits.TrailingZeros64(in)))<<n.free | bits)
		}
	}
	allowed := everywhere(true)
	for _, p := range n.fixed {
		t := &n.list[p]
		allowed &= e.of(t.args[0]) ^ everywhere(t.op != temporal.OpAlways)
	}
	for i, p := range n.parts {
		// An eventually is an always with everything the other way round.
		flip := n.list[p].op == temporal.OpEventually
		a, bit := e.of(n.list[p].args[0])^everywhere(flip), (bits>>i&1 != 0) != flip
		// marked has the classes with the mark, and known those for which the next bit is known. Then it is the same as this one.
		marked, known := everywhere(true), everywhere(true)
		if bit {
			allowed &= a
		} else {
			// If a is false, this says nothing about the rest.
			marked, known = ^a, a
		}
		marks[i/64][i%64] = marked
		each(^known, func(rule uint32) { n.rules[rule].free |= 1 << i })
		if bits>>i&1 != 0 {
			each(known, func(rule uint32) { n.rules[rule].ones |= 1 << i })
		}
	}
	each(allowed, func(rule uint32) { n.rules[rule].allowed = true })
	for i, o := range n.often {
		mark := n.free + i
		marks[mark/64][mark%64] = e.of(n.inner(o)) ^ everywhere(n.list[o].op != temporal.OpAlways)
	}
	for word, b := range marks {
		b.turn()
		for lane := range count {
			n.marksOf((first+uint32(lane))<<n.free | bits)[word] = b[lane]
		}
	}
}

// steps calls f for each step from a node that a filter lets through, until f returns false. It also gives f the rule of the step.
func (n *nodes) steps(node uint32, in *filter, f func(to, rule uint32) bool) error {
	state, bits := node>>n.free, node&(1<<n.free-1)
	to, kinds := n.graph.Steps(state)
	for i := -1; i < len(to); i++ {
		next, kind := state, n.graph.Stay[state]
		if i >= 0 {
			if next, kind = to[i], kinds[i]; next == state {
				continue
			}
		}
		rule := n.class[kind]<<n.free | bits
		if !n.passes(in, rule) {
			if err := n.tick(1); err != nil {
				return err
			}
			continue
		}
		r := &n.rules[rule]
		for sub := uint32(0); ; {
			if err := n.tick(1); err != nil {
				return err
			}
			if !f(next<<n.free|r.ones|sub, rule) {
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
	kinds := make([]uint32, 0, lanes)
	for some := range slices.Chunk(n.graph.Initial, lanes) {
		if err := n.tick(len(some)); err != nil {
			return err
		}
		kinds = kinds[:0]
		for _, s := range some {
			kinds = append(kinds, n.graph.Stay[s])
		}
		if err := e.load(kinds...); err != nil {
			return err
		}
		if err := e.run(0); err != nil {
			return err
		}
		right := everywhere(true)
		for _, w := range plain {
			right &= e.of(w.term) ^ everywhere(!w.value)
		}
		for lane, s := range some {
			if right>>lane&1 == 0 {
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
	}
	return nil
}
