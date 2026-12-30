package search

import (
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// id is the number of a simplified formula. Two formulas that are the same after simplifying have the same number.
type id int32

const (
	no id = iota
	yes
)

// term is a simplified formula.
type term struct {
	op     temporal.Op
	args   []id
	cond   int
	steady bool
	// temporal terms have a temporal operator.
	temporal bool
	// formula is the term as a formula, for the proof.
	formula *temporal.Formula
	// hash is where the term is in ids.
	hash uint64
}

type terms struct {
	list []term
	// ids has the terms by a hash of their parts.
	ids map[uint64][]id
	// done has the terms of formulas.
	done map[*temporal.Formula]id
	// New maps in place of these would take most of the time of a small problem. All copies of a searcher share them. So a function empties or fills a set before it uses it, and until it is done with it, it calls nothing that uses the same one.
	sets struct {
		// in and out are for shorter and fewest, and in is also for the notes in solve.
		in, out wantSet
		// The others are for the functions with these names. above and inside are for steadyBelow.
		flat, problem, below, above, inside wantSet
	}
	// property is how many terms the property has. They come first, and nobody forgets them. lasting has what the graph makes sure about those that are conditions, once somebody has asked for it.
	property int
	lasting  []lasting
}

func newTerms() *terms {
	return &terms{
		list: []term{{op: temporal.OpOr, steady: true, formula: temporal.False}, {op: temporal.OpAnd, steady: true, formula: temporal.True}},
		ids:  map[uint64][]id{},
		done: map[*temporal.Formula]id{},
	}
}

func constant(v bool) id {
	if v {
		return yes
	}
	return no
}

func (t *terms) intern(op temporal.Op, cond int, args ...id) id {
	h := uint64(op)*0x9E3779B97F4A7C15 ^ uint64(cond)
	for _, a := range args {
		h = (h ^ uint64(a)) * 0x100000001B3
	}
	for _, i := range t.ids[h] {
		if o := &t.list[i]; o.op == op && o.cond == cond && slices.Equal(o.args, args) {
			return i
		}
	}
	n := term{op: op, args: args, cond: cond, steady: op != temporal.OpCond, hash: h}
	f := &temporal.Formula{Op: op, Cond: cond}
	for _, a := range args {
		n.steady = n.steady && t.list[a].steady
		n.temporal = n.temporal || t.list[a].temporal
		f.Args = append(f.Args, t.list[a].formula)
	}
	if op == temporal.OpAlways || op == temporal.OpEventually {
		// The arguments of always(always(a)) are gone, so this is always(eventually(a)) or eventually(always(a)).
		inner := t.list[args[0]].op
		n.steady, n.temporal = inner == temporal.OpAlways || inner == temporal.OpEventually, true
	}
	n.formula = f
	i := id(len(t.list))
	t.list, t.ids[h] = append(t.list, n), append(t.ids[h], i)
	return i
}

// forget forgets all terms but the first ones. The formulas that somebody asked for with of must be among those.
func (t *terms) forget(size int) {
	for i := len(t.list) - 1; i >= size; i-- {
		h := t.list[i].hash
		// The newest one is the last one.
		if t.ids[h] = t.ids[h][:len(t.ids[h])-1]; len(t.ids[h]) == 0 {
			delete(t.ids, h)
		}
	}
	clear(t.list[size:])
	t.list = t.list[:size]
}

func (t *terms) of(f *temporal.Formula) id {
	if i, ok := t.done[f]; ok {
		return i
	}
	var i id
	if f.Op == temporal.OpCond {
		i = t.intern(temporal.OpCond, f.Cond)
	} else {
		args := make([]id, len(f.Args))
		for j, a := range f.Args {
			args[j] = t.of(a)
		}
		i = t.build(f.Op, args)
	}
	t.done[f] = i
	return i
}

func (t *terms) not(a id) id {
	switch {
	case a <= yes:
		return yes - a
	case t.list[a].op == temporal.OpNot:
		return t.list[a].args[0]
	}
	return t.intern(temporal.OpNot, 0, a)
}

// build makes a simplified term. It can change args.
func (t *terms) build(op temporal.Op, args []id) id {
	switch op {
	case temporal.OpNot:
		return t.not(args[0])
	case temporal.OpAnd, temporal.OpOr:
		decides := constant(op == temporal.OpOr)
		kept := args[:0]
		for _, a := range args {
			if a == decides {
				return a
			}
			if a > yes {
				kept = append(kept, a)
			}
		}
		switch len(kept) {
		case 0:
			return yes - decides
		case 1:
			return kept[0]
		}
		return t.intern(op, 0, slices.Clip(kept)...)
	}
	switch a := t.list[args[0]]; {
	case a.steady || a.op == op:
		return args[0]
	case a.op == temporal.OpNot && op == temporal.OpAlways:
		return t.not(t.build(temporal.OpEventually, slices.Clone(a.args)))
	case a.op == temporal.OpNot:
		return t.not(t.build(temporal.OpAlways, slices.Clone(a.args)))
	}
	return t.intern(op, 0, args...)
}

// replace returns a term with a constant in place of another one.
func (t *terms) replace(in, old id, by bool, done map[id]id) id {
	switch {
	case in == old:
		return constant(by)
	case !t.list[in].temporal:
		// A steady formula that is no constant has a temporal operator.
		return in
	}
	if r, ok := done[in]; ok {
		return r
	}
	args := slices.Clone(t.list[in].args)
	for i, a := range args {
		args[i] = t.replace(a, old, by, done)
	}
	r := t.build(t.list[in].op, args)
	done[in] = r
	return r
}

// steadyBelow returns a steady formula right below a temporal operator in a problem, as large as possible there, or no if there is none. If there are several of these in each other, it is the innermost one, since it can make the outer
// ones simpler.
func (t *terms) steadyBelow(p problem) id {
	t.sets.above.empty()
	var visit func(i id) id
	visit = func(i id) id {
		n := &t.list[i]
		if !n.temporal || !t.sets.above.addTerm(i) {
			return no
		}
		for _, a := range n.args {
			if s := visit(a); s != no {
				return s
			}
		}
		if n.op != temporal.OpAlways && n.op != temporal.OpEventually {
			return no
		}
		t.sets.inside.empty()
		return t.largestSteady(n.args[0])
	}
	for _, w := range p {
		if s := visit(w.term); s != no {
			return s
		}
	}
	return no
}

// largestSteady looks for a steady formula in a term, but not below a temporal operator. t.sets.inside has those that it has seen.
func (t *terms) largestSteady(i id) id {
	n := &t.list[i]
	if !t.sets.inside.addTerm(i) {
		return no
	}
	if n.steady && i > yes {
		return i
	}
	if n.op == temporal.OpNot || n.op == temporal.OpAnd || n.op == temporal.OpOr {
		for _, a := range n.args {
			if s := t.largestSteady(a); s != no {
				return s
			}
		}
	}
	return no
}

// want is a formula with the value that it should have at the first place.
type want struct {
	term  id
	value bool
}

// problem is a list of formulas with their values, as flat returns them. It is nil if one of them cannot have its value.
type problem []want

// problem returns the one for some formulas.
func (t *terms) problem(wants ...want) problem {
	p := problem(t.flat(wants...))
	t.sets.problem.empty()
	for _, w := range p {
		if t.sets.problem.add(w); w.term == constant(!w.value) || t.sets.problem.has(want{w.term, !w.value}) {
			return nil
		}
	}
	return p
}

// flat returns formulas that together say the same, each of them once. None of them is a "not", an "and" that should be true, or an "or" that should be false.
func (t *terms) flat(wants ...want) []want {
	if len(wants) == 1 {
		if op := t.list[wants[0].term].op; op != temporal.OpNot && op != temporal.OpAnd && op != temporal.OpOr {
			return wants
		}
	}
	all := make([]want, 0, len(wants))
	t.sets.flat.empty()
	var add func(w want)
	add = func(w want) {
		if !t.sets.flat.add(w) {
			return
		}
		switch n := &t.list[w.term]; {
		case n.op == temporal.OpNot:
			add(want{n.args[0], !w.value})
		case n.op == temporal.OpAnd && w.value || n.op == temporal.OpOr && !w.value:
			for _, a := range n.args {
				add(want{a, w.value})
			}
		default:
			all = append(all, w)
		}
	}
	for _, w := range wants {
		add(w)
	}
	return all
}

// cases returns the formulas that can take the place of w for the rule "either", or nil if it has no cases.
func (t *terms) cases(w want) (cases []id) {
	n := &t.list[w.term]
	op := temporal.OpOr
	if !w.value {
		op = temporal.OpAnd
	}
	below := n.op == temporal.OpEventually && w.value || n.op == temporal.OpAlways && !w.value
	switch {
	case !n.temporal:
		return nil
	case n.op == op:
		return n.args
	case below && t.list[n.args[0]].op == op && t.list[n.args[0]].temporal:
		// Without temporal operators in it, one bit is enough for all parts.
		for _, a := range slices.Clone(t.list[n.args[0]].args) {
			cases = append(cases, t.build(n.op, []id{a}))
		}
	}
	return cases
}

// hasAll reports whether has is true for all formulas, such as those of a note.
func hasAll(all []want, has func(want) bool) bool {
	return !slices.ContainsFunc(all, func(w want) bool { return !has(w) })
}

// replaceAll returns a problem in which a steady formula has a value, and is gone everywhere else.
func (t *terms) replaceAll(p problem, on id, value bool) problem {
	next, done := []want{{on, value}}, map[id]id{}
	for _, w := range p {
		next = append(next, want{t.replace(w.term, on, value, done), w.value})
	}
	return t.problem(next...)
}
