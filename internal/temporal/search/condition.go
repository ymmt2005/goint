package search

import (
	"math/bits"
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// condition says which marks must occur infinitely often: all those in yes, none in no, and what the formulas in or say.
type condition struct {
	yes, no uint64
	or      []want
	// terms are those in or, each of them after its parts.
	terms []id
	// notes are those of docs/temporal.md: another condition is about the loops that also meet all demands of one of these. done says whether this condition has all demands of one, if somebody has asked.
	notes [][]want
	done  tri
}

// planKey is what a plan is for: a condition, the marks that some steps have, and those that all of them have.
type planKey struct {
	condition *condition
	some, all uint64
}

// maxPlans limits how much the plans remember, in formulas and terms. It is some 10 MB.
const maxPlans = 1 << 20

// plan says what the next rule is for a condition and steps with some marks. Many components have the same one.
type plan struct {
	// value is true if a loop through all steps meets the condition, and false if the steps rule it out. Otherwise the rest says how to go on.
	value tri
	// avoid is the set for the rule "avoid". If it is empty, the rule is "choose" for the formula or[at] of the condition. left has the condition for each part of it that somebody asked for, once there is one. notes has the notes for all parts, of which each condition has the first ones.
	avoid uint64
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

// condition returns one from the marks in yes and no, and from steady formulas.
func (n *nodes) condition(yes, no uint64, wants []want) *condition {
	c := &condition{yes: yes, no: no}
	isMark := func(i id) bool { return n.list[i].isPart() }
	for _, w := range n.flat(wants...) {
		if !isMark(w.term) {
			c.or = append(c.or, w)
			continue
		}
		mark, value := n.mark(w.term)
		if value == w.value {
			c.yes |= mark
		} else {
			c.no |= mark
		}
	}
	var in []id
	for _, w := range c.or {
		in = append(in, w.term)
	}
	c.terms = n.below(in, isMark)
	return c
}

// mark returns the mark of a formula, and its value if the mark occurs infinitely often. For eventually(always(a)), the mark is that a is false.
func (n *nodes) mark(i id) (mark uint64, value bool) {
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
func (n *nodes) values(c *condition, often, possible uint64) values {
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
			if often&mark != 0 {
				is = isTrue
			} else if possible&mark == 0 {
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
func (n *nodes) value(c *condition, often, possible uint64) tri {
	// What a condition demands is known.
	is, may := often|c.yes, possible&^c.no
	if is&^may != 0 {
		return isFalse
	}
	v := n.values(c, is, may)
	all := isTrue
	for _, w := range c.or {
		all = min(all, v.want(w))
	}
	if all == isTrue && (c.yes&^often != 0 || c.no&possible != 0) {
		return unknown
	}
	return all
}

// plan returns what to do for a condition and steps that have the marks in some, and all of them those in all.
func (n *nodes) plan(c *condition, some, all uint64) (*plan, error) {
	key := planKey{c, some, all}
	if p, ok := n.plans[key]; ok {
		return p, nil
	}
	p := &plan{value: n.value(c, some, some)}
	n.remember(1)
	n.plans[key] = p
	if p.value == isFalse && n.value(c, all, some) != isFalse {
		p.value = unknown
	}
	if p.value != unknown {
		return p, n.tick(1 + len(c.terms))
	}
	for rest := some &^ all &^ c.yes; rest != 0; rest &= rest - 1 {
		if mark := rest & -rest; n.value(c, all|mark, some) == isFalse {
			p.avoid |= mark
		}
		if err := n.tick(1 + len(c.terms)); err != nil {
			return nil, err
		}
	}
	if p.avoid != 0 {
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
		return c.yes&mark != 0
	}
	return c.no&mark != 0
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
		left := n.condition(c.yes, c.no, append(or, want{args[part], on.value}))
		left.notes = p.notes[:len(c.notes)+part]
		n.remember(len(left.or) + len(left.terms))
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
func (n *nodes) needed(some uint64) uint64 {
	need := some & (1<<(n.free+len(n.often)) - 1)
	for i := range bits.Len64(need) {
		if one := uint64(1) << i; need&one != 0 && n.value(n.root, need&^one, some) == isTrue {
			need &^= one
		}
	}
	return need
}
