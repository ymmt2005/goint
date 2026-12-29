package temporal

import (
	"errors"
	"math"
	"slices"
	"unsafe"
)

// nodes has the bits and the marks of one problem.
type nodes struct {
	*Checker
	problem []want
	// parts and often are the terms with a mark, and bit and mark have their numbers. fixed are the parts without a free bit.
	parts, fixed, often []int
	bit, mark           map[int]int
	// before has the terms that a rule needs, and always the parts of a term before the term itself.
	before []place
	// class has the same number for two kinds if the rules cannot tell them apart, and rules what is known for each class and all ways to set the free bits.
	class []uint32
	// kind has the first kind of each class.
	kind  []uint32
	rules []rule
	// sets has the marks of each rule, one after the other. Each has some words.
	sets  []uint64
	words int
	// is and not are the marks that occur infinitely often and those that do not, while somebody looks at a condition.
	is, not Set
	// value and answer have the values of terms while somebody works them out.
	value  []bool
	answer []answer
	// at has the numbers of the nodes for a step with the rule Avoid.
	at []uint32
}

// place is a term with the number of its bit, or with one of the others.
type place struct{ term, bit int }

const (
	noBit = -1 - iota
	fixedBit
)

// inside is the goal that the steps between some nodes have no witness for a condition. The steps are those without some marks.
type inside struct {
	*nodes
	condition condition
	// notes are those of a goal.
	notes   [][]want
	set     []uint32
	without Set
	marks   marks
}

// condition has the demands of a condition: marks that must occur infinitely often, marks that must not, and any others.
type condition struct {
	yes, no Set
	or      []want
	// terms has the terms in or, and always the parts of a term before the term itself. The number of a mark is in the place of a bit.
	terms []place
	// All goals with this condition share uses.
	uses *uses
}

// uses has parts of a condition with the demands that contain each mark, once somebody has asked. Large demands are together in one part, since they can have the same terms, and one after the other would be more work.
type uses struct{ of map[int][]condition }

// marks are those that some of the steps have, and those that all of them have.
type marks struct{ some, all Set }

// totals has the marks of the steps between the nodes with each number. Most numbers have only one node, and steps with only one rule. So only the others need sets of their own.
type totals struct {
	*nodes
	of []total
	// sums has two sets for each number whose steps have more than one rule: the marks that some of the steps have, and those that all of them have. They are in blocks, so that none is large.
	sums [][]uint64
	// count is how many of these numbers there are.
	count int
}

// sumsInBlock is how many numbers have their sets in the same block.
const sumsInBlock = 1 << 10

// total is what is known of one number. rule is one more than the place of the first rule, or 0 if there is no step. sum is one more than the place in sums, or 0 if there is no other rule.
type total struct{ rule, sum uint32 }

func (t *totals) add(number, rule uint32) {
	b := &t.of[number]
	switch {
	case b.rule == 0:
		b.rule = rule + 1
	case b.sum == 0 && b.rule == rule+1:
	default:
		if b.sum == 0 {
			first := t.marksOf(b.rule - 1)
			if t.count%sumsInBlock == 0 {
				t.sums = append(t.sums, nil)
			}
			last := &t.sums[len(t.sums)-1]
			*last = append(append(*last, first...), first...)
			t.count++
			b.sum = uint32(t.count)
		}
		m := t.sum(b.sum)
		for i, w := range t.marksOf(rule) {
			m.some[i] |= w
			m.all[i] &= w
		}
	}
}

func (t *totals) sum(n uint32) marks {
	both := t.sums[(n-1)/sumsInBlock][int((n-1)%sumsInBlock)*2*t.words:][:2*t.words]
	return marks{both[:t.words], both[t.words:]}
}

// marks returns those of the steps between the nodes with a number, if there is one.
func (t *totals) marks(b total) marks {
	if b.sum != 0 {
		return t.sum(b.sum)
	}
	one := t.marksOf(b.rule - 1)
	return marks{one, one}
}

// paths checks a step with the rule Paths.
func (c *Checker) paths(s Step, problem []want) ([]goal, error) {
	if s.Nodes == nil {
		return nil, errors.New("the rule has no nodes")
	}
	n := &nodes{Checker: c, problem: problem, bit: map[int]int{}, mark: map[int]int{}}
	if len(s.Nodes.Parts) > 30 {
		return nil, errors.New("the bits have no place")
	}
	if uint64(c.graph.Len())<<len(s.Nodes.Parts) > math.MaxUint32 {
		return nil, errors.New("there are too many nodes")
	}
	if err := n.assign(s.Nodes); err != nil {
		return nil, err
	}
	n.value, n.answer = make([]bool, len(n.list)), make([]answer, len(n.list))
	n.is, n.not = n.newMarks(), n.newMarks()
	n.words = len(n.is)
	if err := n.starts(s.Number); err != nil {
		return nil, err
	}
	if err := n.classes(); err != nil {
		return nil, err
	}
	i := &inside{nodes: n, condition: condition{yes: n.newMarks(), no: n.newMarks()}}
	for mark := range n.parts {
		i.condition.yes.Add(mark)
	}
	n.demand(&i.condition, slices.DeleteFunc(slices.Clone(problem), func(w want) bool { return !n.isDemand(w.term) })...)
	return i.order(s.Number)
}

// newMarks returns an empty set of marks.
func (n *nodes) newMarks() Set { return NewSet(max(1, len(n.parts)+len(n.often))) }

// assign gives bits and marks to terms. This is point 2.
func (n *nodes) assign(p *Nodes) error {
	add := func(f *Formula, bit int) (int, error) {
		id := n.of(f)
		if !n.list[id].isPart() {
			return 0, errors.New("a part has no temporal operator")
		}
		if _, twice := n.bit[id]; twice {
			return 0, errors.New("a part is there twice")
		}
		n.bit[id] = bit
		return id, nil
	}
	for i, f := range p.Parts {
		id, err := add(f, i)
		if err != nil {
			return err
		}
		n.parts = append(n.parts, id)
	}
	for _, f := range p.Fixed {
		id, err := add(f, fixedBit)
		if err != nil {
			return err
		}
		if !slices.Contains(n.problem, want{id, n.list[id].op == OpAlways}) {
			return errors.New("a formula can have another value at a start")
		}
		n.fixed = append(n.fixed, id)
	}
	for i, f := range p.Often {
		id := n.of(f)
		if t := n.list[id]; !t.steady || !t.isPart() {
			return errors.New("the formula does not speak of what happens infinitely often")
		}
		n.often = append(n.often, id)
		n.mark[id] = len(p.Parts) + i
	}

	// Each formula in one of these needs a bit, if it begins with a temporal operator.
	var needs []int
	for _, id := range slices.Concat(n.parts, n.fixed) {
		needs = append(needs, n.list[id].args[0])
	}
	for _, id := range n.often {
		needs = append(needs, n.inner(id))
	}
	n.before = n.below(needs, n.bit)
	for _, p := range n.before {
		if p.bit == noBit && n.list[p.term].isPart() {
			return errors.New("a formula has no bit")
		}
	}
	for _, w := range n.problem {
		if _, part := n.bit[w.term]; !part && n.list[w.term].temporal && !n.isDemand(w.term) {
			return errors.New("the value of a formula is not known at a start")
		}
	}
	return nil
}

// inner returns a of always(eventually(a)) and eventually(always(a)).
func (t *terms) inner(id int) int { return t.list[t.list[id].args[0]].args[0] }

// below returns all terms in some terms, each after its own parts. It does not look into one that has a number in stop.
func (t *terms) below(in []int, stop map[int]int) (all []place) {
	// A term has the number of this call if it was there already.
	t.calls++
	t.seen = append(t.seen, make([]int, max(0, len(t.list)-len(t.seen)))...)
	var visit func(id int)
	visit = func(id int) {
		if t.seen[id] == t.calls {
			return
		}
		t.seen[id] = t.calls
		number, ok := stop[id]
		if !ok {
			number = noBit
			for _, a := range t.list[id].args {
				visit(a)
			}
		}
		all = append(all, place{id, number})
	}
	for _, id := range in {
		visit(id)
	}
	return all
}

// isDemand reports whether a formula of the problem is made of marks, and so a demand of the condition.
func (n *nodes) isDemand(id int) bool {
	if _, part := n.bit[id]; part || !n.list[id].temporal {
		return false
	}
	return !slices.ContainsFunc(n.below([]int{id}, n.mark), func(p place) bool {
		op := n.list[p.term].op
		return p.bit == noBit && op != OpNot && op != OpAnd && op != OpOr
	})
}

// evaluate puts the values of some terms into n.value, for a step of some kind from a state with some bits.
func (n *nodes) evaluate(all []place, kind uint32, bits uint64) {
	for _, p := range all {
		t := &n.list[p.term]
		is := false
		switch {
		case p.bit == fixedBit:
			is = t.op == OpAlways
		case p.bit != noBit:
			is = bits>>p.bit&1 != 0
		case t.op == OpCond:
			is = n.graph.True[kind].Has(t.cond)
		case t.op == OpNot:
			is = !n.value[t.args[0]]
		case t.op == OpAnd:
			is = !slices.ContainsFunc(t.args, func(a int) bool { return !n.value[a] })
		case t.op == OpOr:
			is = slices.ContainsFunc(t.args, func(a int) bool { return n.value[a] })
		}
		n.value[p.term] = is
	}
}

// classify gives two kinds of steps the same number if some terms without temporal operators have the same values. kinds has the first kind of each number.
func (n *nodes) classify(of []int) (class, kinds []uint32, err error) {
	all := n.below(of, nil)
	numbers := map[string]uint32{}
	key := make([]byte, (len(of)+7)/8)
	if err := n.stop.Room(4 * len(n.graph.True)); err != nil {
		return nil, nil, err
	}
	class = make([]uint32, 0, len(n.graph.True))
	for kind := range uint32(len(n.graph.True)) {
		if err := n.tick(1 + len(all)); err != nil {
			return nil, nil, err
		}
		n.evaluate(all, kind, 0)
		clear(key)
		for i, id := range of {
			if n.value[id] {
				key[i/8] |= 1 << (i % 8)
			}
		}
		number, ok := numbers[string(key)]
		if !ok {
			number = uint32(len(kinds))
			numbers[string(key)] = number
			if kinds, err = Append(n.stop, kinds, kind); err != nil {
				return nil, nil, err
			}
		}
		class = append(class, number)
	}
	return class, kinds, nil
}

// starts returns an error if a start has no number. This is point 3.
func (n *nodes) starts(numbers []uint32) error {
	if len(numbers) != n.graph.Len()<<len(n.parts) {
		return errors.New("each node needs a number")
	}
	var plain []int
	for _, w := range n.problem {
		if !n.list[w.term].temporal {
			plain = append(plain, w.term)
		}
	}
	class, _, err := n.classify(plain)
	if err != nil {
		return err
	}
	all := n.below(plain, nil)
	for _, s := range n.graph.Initial {
		// The conditions outside of all temporal operators must be about the state, and so the same for all steps.
		stay := n.graph.Stay[s]
		_, steps := n.graph.Steps(s)
		if err := n.tick(1 + len(steps)); err != nil {
			return err
		}
		if slices.ContainsFunc(steps, func(k uint32) bool { return class[k] != class[stay] }) {
			return errors.New("a condition outside of all temporal operators is not about the state")
		}
		n.evaluate(all, stay, 0)
		for bits := range uint64(1) << len(n.parts) {
			if err := n.tick(1); err != nil {
				return err
			}
			if numbers[uint64(s)<<len(n.parts)|bits] == 0 && n.isStart(bits) {
				return errors.New("a start has no number")
			}
		}
	}
	return nil
}

// isStart reports whether an initial state with some bits can be the first node. The values of the formulas without temporal operators are known.
func (n *nodes) isStart(bits uint64) bool {
	return !slices.ContainsFunc(n.problem, func(w want) bool {
		switch bit, part := n.bit[w.term]; {
		case part && bit == fixedBit:
			return w.value != (n.list[w.term].op == OpAlways)
		case part:
			return w.value != (bits>>bit&1 != 0)
		}
		return !n.list[w.term].temporal && w.value != n.value[w.term]
	})
}

// rule says what holds for the steps of one class from the states with some bits.
type rule struct {
	known, allowed bool
	// The next bits are ones, and any of the free ones.
	ones, free uint32
}

// classes gives each kind its class. The rules ask for the values of the terms in before.
func (n *nodes) classes() (err error) {
	var conditions []int
	for _, p := range n.before {
		if n.list[p.term].op == OpCond {
			conditions = append(conditions, p.term)
		}
	}
	if n.class, n.kind, err = n.classify(conditions); err != nil {
		return err
	}
	if uint64(len(n.kind))<<len(n.parts) > math.MaxInt32 {
		return errors.New("there are too many different steps")
	}
	rules := len(n.kind) << len(n.parts)
	if err := n.stop.Room(rules * int(unsafe.Sizeof(rule{}))); err != nil {
		return err
	}
	n.rules = make([]rule, rules)
	if err := n.stop.Room(8 * rules * n.words); err != nil {
		return err
	}
	n.sets = make([]uint64, rules*n.words)
	return nil
}

// marksOf returns the marks of a rule.
func (n *nodes) marksOf(rule uint32) Set { return n.sets[int(rule)*n.words:][:n.words] }

// rule returns the place of the one for the steps of a kind from the states with some bits.
func (n *nodes) rule(kind, bits uint32) uint32 {
	class := n.class[kind]
	at := class<<len(n.parts) | bits
	r := &n.rules[at]
	if r.known {
		return at
	}
	*r = rule{known: true, allowed: true}
	marks := n.marksOf(at)
	n.evaluate(n.before, n.kind[class], uint64(bits))
	for _, id := range n.fixed {
		// Its value stays the same only if a has it, too.
		if t := n.list[id]; n.value[t.args[0]] != (t.op == OpAlways) {
			r.allowed = false
		}
	}
	for i, id := range n.parts {
		t, bit := n.list[id], bits>>i&1 != 0
		a := n.value[t.args[0]]
		// These say whether the next bit can be true, and false.
		var one, zero bool
		if t.op == OpAlways {
			one, zero = bit == a, !bit
		} else {
			one, zero = bit, bit == a
		}
		if t.op == OpAlways && (!a || bit) || t.op == OpEventually && (a || !bit) {
			marks.Add(i)
		}
		switch {
		case !one && !zero:
			r.allowed = false
		case one && zero:
			r.free |= 1 << i
		case one:
			r.ones |= 1 << i
		}
	}
	for i, id := range n.often {
		if n.value[n.inner(id)] == (n.list[id].op == OpAlways) {
			marks.Add(len(n.parts) + i)
		}
	}
	return at
}

// markOf returns the mark of always(eventually(a)) or eventually(always(a)), and whether it occurs infinitely often if the formula has its value.
func (n *nodes) markOf(w want) (mark int, often, ok bool) {
	number, ok := n.mark[w.term]
	return number, w.value == (n.list[w.term].op == OpAlways), ok
}

// has reports whether a condition has a demand.
func (n *nodes) has(c *condition, w want) bool {
	switch mark, often, ok := n.markOf(w); {
	case !ok:
		return slices.Contains(c.or, w)
	case often:
		return c.yes.Has(mark)
	default:
		return c.no.Has(mark)
	}
}

// demand adds steady formulas to a condition.
func (n *nodes) demand(c *condition, wants ...want) {
	for _, w := range n.flatten(wants...) {
		switch mark, often, ok := n.markOf(w); {
		case !ok:
			c.or = append(c.or, w)
		case often:
			c.yes.Add(mark)
		default:
			c.no.Add(mark)
		}
	}
	c.terms, c.uses = n.termsOf(c.or), &uses{}
}

// with returns parts of a condition: each has the same marks, and one or more of the demands. All demands that contain the mark are in one of them.
func (n *nodes) with(c condition, mark int) ([]condition, error) {
	if c.uses.of == nil {
		c.uses.of = map[int][]condition{}
		add := func(demands []want, terms []place) {
			part := condition{yes: c.yes, no: c.no, or: demands, terms: terms}
			for _, p := range part.terms {
				if p.bit != noBit {
					c.uses.of[p.bit] = append(c.uses.of[p.bit], part)
				}
			}
		}
		var large []want
		work := 0
		for _, w := range c.or {
			terms := n.termsOf([]want{w})
			work += len(terms)
			if len(terms)*len(c.or) > 4*len(c.terms) {
				large = append(large, w)
			} else {
				add([]want{w}, terms)
			}
		}
		add(large, n.termsOf(large))
		if err := n.tick(work); err != nil {
			return nil, err
		}
	}
	if of := c.uses.of[mark]; len(of) > 0 {
		return of, nil
	}
	return []condition{c}, nil
}

// termsOf returns the terms in some demands, each after its own parts.
func (n *nodes) termsOf(demands []want) []place {
	var in []int
	for _, w := range demands {
		in = append(in, w.term)
	}
	return n.below(in, n.mark)
}

// answer is a value that can be unknown. So min is "and", max is "or", and - is "not".
type answer int8

const (
	no answer = iota - 1
	unknown
	yes
)

// ruledOut reports whether steps with some marks rule out a condition.
func (n *nodes) ruledOut(c condition, m marks) (bool, error) {
	is, not := n.is, n.not
	for i := range n.words {
		is[i], not[i] = m.all[i]|c.yes[i], ^m.some[i]|c.no[i]
	}
	if is.Meets(not) {
		return true, nil
	}
	for _, p := range c.terms {
		t, v := &n.list[p.term], unknown
		switch {
		case p.bit != noBit:
			// The mark of eventually(always(a)) is that a is false.
			if is.Has(p.bit) {
				v = yes
			} else if not.Has(p.bit) {
				v = no
			}
			if t.op == OpEventually {
				v = -v
			}
		case t.op == OpNot:
			v = -n.answer[t.args[0]]
		case t.op == OpAnd:
			v = yes
			for _, a := range t.args {
				v = min(v, n.answer[a])
			}
		default:
			v = no
			for _, a := range t.args {
				v = max(v, n.answer[a])
			}
		}
		n.answer[p.term] = v
	}
	return slices.ContainsFunc(c.or, func(w want) bool {
		if w.value {
			return n.answer[w.term] == no
		}
		return n.answer[w.term] == yes
	}), n.tick(1 + n.words + len(c.terms))
}

// avoid checks a step with the rule Avoid. This is point 5.
func (i *inside) avoid(s Step) ([]goal, error) {
	if len(s.Marks) != i.words || s.Marks.IsEmpty() {
		return nil, errors.New("there are no such marks")
	}
	for mark := range 64 * i.words {
		if !s.Marks.Has(mark) {
			continue
		}
		if mark >= len(i.parts)+len(i.often) {
			return nil, errors.New("there are no such marks")
		}
		// Only the demands with this mark in them can become false with it. A part of a condition rules out less, so this never accepts too much.
		parts, err := i.with(i.condition, mark)
		if err != nil {
			return nil, err
		}
		out := false
		for _, part := range parts {
			part.yes = slices.Clone(part.yes)
			part.yes.Add(mark)
			if out, err = i.ruledOut(part, i.marks); err != nil {
				return nil, err
			}
			if out {
				break
			}
		}
		if !out {
			return nil, errors.New("a path can have a mark again and again, and meet the condition")
		}
	}
	next := *i
	next.without = slices.Clone(s.Marks)
	next.without.AddAll(i.without)
	return next.order(s.Number)
}

// choose checks a step with the rule Choose. This is point 5.
func (i *inside) choose(on *Formula) (left []goal, err error) {
	at := i.find(on, i.condition.or)
	if at < 0 {
		return nil, errors.New("the condition has no such formula")
	}
	// It is an "or" that should be true, or an "and" that should be false.
	w, notes := i.condition.or[at], slices.Clone(i.notes)
	for _, a := range i.list[w.term].args {
		// This case is about the paths for which none of the cases before it is true.
		part := i.flatten(want{a, w.value})
		next := *i
		next.notes = notes
		notes = append(notes, part)
		next.condition.yes, next.condition.no = slices.Clone(next.condition.yes), slices.Clone(next.condition.no)
		next.condition.or = slices.Delete(slices.Clone(i.condition.or), at, at+1)
		i.demand(&next.condition, part...)
		out, err := i.ruledOut(next.condition, i.marks)
		if err != nil {
			return nil, err
		}
		if !out && !hasNote(next.notes, func(w want) bool { return i.has(&next.condition, w) }) {
			left = append(left, goal{inside: &next})
		}
	}
	return left, nil
}

// order checks new numbers for the nodes, and returns what is left to show for them. This is points 4 and 5.
func (i *inside) order(numbers []uint32) (left []goal, err error) {
	at, highest, err := i.byNode(numbers)
	if err != nil {
		return nil, err
	}
	if i.set != nil {
		defer func() {
			for _, v := range i.set {
				at[v] = 0
			}
		}()
	}
	if err := i.stop.Room((int(highest) + 1) * int(unsafe.Sizeof(total{}))); err != nil {
		return nil, err
	}
	between := &totals{nodes: i.nodes, of: make([]total, uint64(highest)+1)}
	if err := i.each(at, func(v uint32) error { return i.steps(at, v, between) }); err != nil {
		return nil, err
	}
	// Many numbers have only steps with the same rule.
	known, open := map[uint32]bool{}, map[uint32]*inside{}
	for number, b := range between.of {
		if err := i.tick(1); err != nil {
			return nil, err
		}
		if b.rule == 0 {
			continue
		}
		m := between.marks(b)
		out, ok := known[b.rule]
		if !ok || b.sum != 0 {
			if out, err = i.ruledOut(i.condition, m); err != nil {
				return nil, err
			}
			if b.sum == 0 {
				known[b.rule] = out
			}
		}
		if !out {
			next := &inside{nodes: i.nodes, condition: i.condition, notes: i.notes, without: i.without, marks: m}
			open[uint32(number)] = next
			if left, err = Append(i.stop, left, goal{inside: next}); err != nil {
				return nil, err
			}
		}
	}
	return left, i.each(at, func(v uint32) (err error) {
		if o := open[at[v]]; o != nil {
			o.set, err = Append(i.stop, o.set, v)
		}
		return err
	})
}

// byNode returns the numbers by node, and the highest one. Nodes outside of the set have the number 0.
func (i *inside) byNode(numbers []uint32) (at []uint32, highest uint32, err error) {
	for _, x := range numbers {
		highest = max(highest, x)
	}
	switch {
	case int64(highest) > int64(len(numbers)):
		// There must be a place for the marks of each number.
		return nil, 0, errors.New("a number is too high")
	case i.set == nil:
		return numbers, highest, nil
	case len(numbers) != len(i.set) || slices.Contains(numbers, 0):
		return nil, 0, errors.New("each node needs a number")
	case i.at == nil:
		nodes := i.graph.Len() << len(i.parts)
		if err := i.stop.Room(4 * nodes); err != nil {
			return nil, 0, err
		}
		i.at = make([]uint32, nodes)
	}
	for j, v := range i.set {
		i.at[v] = numbers[j]
	}
	return i.at, highest, nil
}

// each calls f for all nodes that have a number.
func (i *inside) each(at []uint32, f func(v uint32) error) error {
	count := len(i.set)
	if i.set == nil {
		count = len(at)
	}
	for j := range count {
		if err := i.tick(1); err != nil {
			return err
		}
		v := uint32(j)
		if i.set != nil {
			v = i.set[j]
		}
		if at[v] != 0 {
			if err := f(v); err != nil {
				return err
			}
		}
	}
	return nil
}

// steps adds the marks of the steps from a node to those with the same number. This is point 4.
func (i *inside) steps(at []uint32, v uint32, between *totals) error {
	free := len(i.parts)
	state, number := v>>free, at[v]
	visit := func(to, kind uint32) error {
		rule := i.rule(kind, v&(1<<free-1))
		r := &i.rules[rule]
		if !r.allowed || i.marksOf(rule).Meets(i.without) {
			return i.tick(1)
		}
		for more := r.free; ; more = (more - 1) & r.free {
			switch next := at[to<<free|r.ones|more]; {
			case next > number:
				return errors.New("a step leads to a higher number")
			case next == 0 && i.set == nil:
				return errors.New("a step leads to a node without a number")
			case next == number:
				between.add(number, rule)
			}
			if err := i.tick(1); err != nil || more == 0 {
				return err
			}
		}
	}
	if err := visit(state, i.graph.Stay[state]); err != nil {
		return err
	}
	to, kinds := i.graph.Steps(state)
	for j, t := range to {
		if err := visit(t, kinds[j]); err != nil {
			return err
		}
	}
	return nil
}
