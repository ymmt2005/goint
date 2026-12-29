package search

import (
	"encoding/binary"
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// condition says which marks must occur infinitely often: all those in yes, none in no, and what the formulas in or say.
type condition struct {
	// number is different for each condition.
	number  uint64
	yes, no temporal.Set
	or      []want
	// terms are those in or, each of them after its parts. matter has the marks in them, and those in no.
	terms  []id
	matter temporal.Set
	// notes are those of docs/temporal.md: another condition is about the loops that also meet all demands of one of these. done says whether this condition has all demands of one, if somebody has asked.
	notes [][]want
	done  tri
}

// maxPlans limits how much the plans remember, in formulas, terms and words of sets. It is some 10 MB.
const maxPlans = 1 << 20

// plan says what the next rule is for a condition and steps with some marks. Many components have the same one.
type plan struct {
	// value is true if a loop through all steps meets the condition, and false if the steps rule it out. Otherwise the rest says how to go on.
	value tri
	// avoid is the set for the rule "avoid". If it is nil, the rule is "choose" for the formula or[at] of the condition. left has the condition for each part of it that somebody asked for, once there is one. notes has the notes for all parts, of which each condition has the first ones.
	avoid temporal.Set
	at    int
	left  []*condition
	notes [][]want
}

// tri is a truth value that can be unknown.
type tri int8

const (
	isFalse tri = iota - 1
	unknown
	isTrue
)

// condition returns one from the marks in yes and no, which it keeps, and from steady formulas.
func (n *nodes) condition(yes, no temporal.Set, wants []want) *condition {
	n.conditions++
	c := &condition{number: n.conditions, yes: yes, no: no}
	isMark := func(i id) bool { return n.list[i].isPart() }
	for _, w := range n.flat(wants...) {
		if !isMark(w.term) {
			c.or = append(c.or, w)
			continue
		}
		mark, value := n.mark(w.term)
		if value == w.value {
			c.yes.Add(mark)
		} else {
			c.no.Add(mark)
		}
	}
	var in []id
	for _, w := range c.or {
		in = append(in, w.term)
	}
	c.terms = n.below(in, isMark)
	c.matter = slices.Clone(c.no)
	for _, i := range c.terms {
		if isMark(i) {
			c.matter.Add(n.marks[i])
		}
	}
	return c
}

// mark returns the number of the mark of a formula, and its value if the mark occurs infinitely often. For eventually(always(a)), the mark is that a is false.
func (n *nodes) mark(i id) (mark int, value bool) {
	return n.marks[i], n.list[i].op == temporal.OpAlways
}

// values has the values of terms, by their numbers.
type values []tri

// want returns the value of a formula that should have some value: true if it has it.
func (v values) want(w want) tri {
	if w.value {
		return v[w.term]
	}
	return -v[w.term]
}

// values returns the values of the formulas in a condition, until the next call, if the marks in often occur infinitely often, those outside of possible do not, and the others may.
func (n *nodes) values(c *condition, often, possible temporal.Set) values {
	v := n.space
	for _, i := range c.terms {
		t := &n.list[i]
		is := unknown
		switch t.op {
		case temporal.OpNot:
			is = -v[t.args[0]]
		case temporal.OpAnd:
			is = isTrue
			for _, a := range t.args {
				is = min(is, v[a])
			}
		case temporal.OpOr:
			is = isFalse
			for _, a := range t.args {
				is = max(is, v[a])
			}
		default:
			mark, value := n.mark(i)
			if often.Has(mark) {
				is = isTrue
			} else if !possible.Has(mark) {
				is = isFalse
			}
			if !value {
				is = -is
			}
		}
		v[i] = is
	}
	return v
}

// value returns the value of a condition if the marks in often occur infinitely often, those outside of possible do not, and the others may.
func (n *nodes) value(c *condition, often, possible temporal.Set) tri {
	// certain says that the steps show all marks in yes and no.
	is, may, certain := n.is, n.may, true
	for i := range n.words {
		is[i], may[i] = often[i]|c.yes[i], possible[i]&^c.no[i]
		if is[i]&^may[i] != 0 {
			return isFalse
		}
		certain = certain && is[i] == often[i] && may[i] == possible[i]
	}
	v := n.values(c, is, may)
	all := isTrue
	for _, w := range c.or {
		all = min(all, v.want(w))
	}
	if all == isTrue && !certain {
		return unknown
	}
	return all
}

// plan returns what to do for a condition and steps that have the marks in some, and all of them those in all.
func (n *nodes) plan(c *condition, some, all temporal.Set) (*plan, error) {
	n.key = binary.LittleEndian.AppendUint64(n.key[:0], c.number)
	for i := range n.words {
		n.key = binary.LittleEndian.AppendUint64(binary.LittleEndian.AppendUint64(n.key, some[i]), all[i])
	}
	if p, ok := n.plans[string(n.key)]; ok {
		return p, nil
	}
	p := &plan{value: n.value(c, some, some)}
	n.remember(2 * n.words)
	n.plans[string(n.key)] = p
	if p.value == isFalse && n.value(c, all, some) != isFalse {
		p.value = unknown
	}
	if p.value != unknown {
		return p, n.tick(1 + n.words + len(c.terms))
	}
	with := slices.Clone(all)
	for mark := range n.free + len(n.often) {
		// No other mark can change the value.
		if !some.Has(mark) || all.Has(mark) || c.yes.Has(mark) || !c.matter.Has(mark) {
			continue
		}
		with.Add(mark)
		if n.value(c, with, some) == isFalse {
			if p.avoid == nil {
				p.avoid = n.newMarks()
			}
			p.avoid.Add(mark)
		}
		copy(with, all)
		if err := n.tick(1 + n.words + len(c.terms)); err != nil {
			return nil, err
		}
	}
	if p.avoid != nil {
		return p, nil
	}
	// One of these is false for a loop through all steps.
	now := n.values(c, some, some)
	p.at = slices.IndexFunc(c.or, func(w want) bool { return now.want(w) == isFalse })
	return p, nil
}

// has reports whether a condition has a demand.
func (n *nodes) has(c *condition, w want) bool {
	if !n.list[w.term].isPart() {
		return slices.Contains(c.or, w)
	}
	mark, value := n.mark(w.term)
	if value == w.value {
		return c.yes.Has(mark)
	}
	return c.no.Has(mark)
}

// hasNote reports whether a condition has all demands of one of its notes.
func (n *nodes) hasNote(c *condition) bool {
	if c.done == unknown {
		c.done = isFalse
		n.work += len(c.notes)
		if slices.ContainsFunc(c.notes, func(note []want) bool { return hasAll(note, func(w want) bool { return n.has(c, w) }) }) {
			c.done = isTrue
		}
	}
	return c.done == isTrue
}

// left returns the condition for a part of the formula for "choose". A loop that also has a part before it is one for the condition of that part.
func (n *nodes) left(c *condition, p *plan, part int) *condition {
	on := c.or[p.at]
	args := n.list[on.term].args
	if p.left == nil {
		p.left = make([]*condition, len(args))
		p.notes = slices.Clone(c.notes)
		for _, a := range args {
			note := n.flat(want{a, on.value})
			p.notes = append(p.notes, note)
			n.remember(len(note))
		}
	}
	if p.left[part] == nil {
		or := slices.Delete(slices.Clone(c.or), p.at, p.at+1)
		left := n.condition(slices.Clone(c.yes), slices.Clone(c.no), append(or, want{args[part], on.value}))
		left.notes = p.notes[:len(c.notes)+part]
		n.remember(len(left.or) + len(left.terms) + n.words)
		p.left[part] = left
	}
	return p.left[part]
}

// remember counts what the plans remember, and forgets all of them if it is too much.
func (n *nodes) remember(more int) {
	if n.planned += 10 + more; n.planned > maxPlans {
		clear(n.plans)
		n.planned = 0
	}
}

// needed returns as few of some marks as possible, so that each loop that has these and none outside of some meets the condition of the problem.
func (n *nodes) needed(some temporal.Set) (need temporal.Set, err error) {
	need = slices.Clone(some)
	for mark := range n.free + len(n.often) {
		if !need.Has(mark) {
			continue
		}
		need.Remove(mark)
		if n.value(n.root, need, some) != isTrue {
			need.Add(mark)
		}
		if err := n.tick(1 + n.words + len(n.root.terms)); err != nil {
			return nil, err
		}
	}
	return need, nil
}
