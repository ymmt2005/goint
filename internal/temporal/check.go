package temporal

import (
	"errors"
	"slices"
)

// This file, terms.go, settle.go and nodes.go have the checker of a proof. If it accepts, the property holds, whatever the search does. So it is as simple as possible, it shares no code with the search, and it uses only what docs/temporal.md
// proves. The comments name the points of the section "The checks" there. proofs/Goint/Checker.lean has the same rules, proved by Lean, and TestLean compares the two.

// Checker checks a proof that a property is true for all behaviors of a graph. It gets one step after another, so nobody has to keep a proof.
type Checker struct {
	*terms
	graph *Graph
	stop  Stop
	// work is how much there was to do since the last question to stop.
	work int
	// open is what the proof must still show. The next step is for the last one.
	open []goal
	// property is how many terms the property has. They come first, and nobody forgets them. lasting has what the graph makes sure about those that are conditions, once a step has asked for it.
	property int
	lasting  []lasting
}

// goal is one thing that a proof must show: that a problem has no solution, or something about nodes.
type goal struct {
	problem []want
	// notes are those of docs/temporal.md. If all formulas of a note have their values for a behavior, it does not matter here, since another goal is about it.
	notes  [][]want
	inside *inside
	// terms is how many terms there were when the goal was made. It has no newer ones.
	terms int
}

// NewChecker returns a checker that waits for the first step of the proof. If stop returns an error, the checker gives up with it.
func NewChecker(g *Graph, property *Formula, stop Stop) *Checker {
	c := &Checker{terms: newTerms(), graph: g, stop: stop}
	c.open = []goal{{problem: c.flatten(want{c.of(property), false})}}
	c.property = len(c.list)
	c.open[0].terms = c.property
	return c
}

// Step returns an error if a step of the proof is wrong. Then nothing changes. After an error of stop, the checker cannot go on.
func (c *Checker) Step(s Step) error {
	if len(c.open) == 0 {
		return errors.New("there is nothing left to show")
	}
	last := len(c.open) - 1
	// All other goals are older than the last one, so nobody needs the terms that are newer.
	c.forget(c.open[last].terms)
	left, err := c.step(s, c.open[last])
	if err != nil {
		return err
	}
	slices.Reverse(left)
	for i := range left {
		left[i].terms = len(c.list)
	}
	// The last goal can have a large condition, and nobody needs it any more.
	c.open[last] = goal{}
	open, err := Append(c.stop, c.open[:last], left...)
	if err != nil {
		// There is still something to show.
		return err
	}
	c.open = open
	return nil
}

// Done returns an error if the proof is not complete. Otherwise, the property holds.
func (c *Checker) Done() error {
	if len(c.open) > 0 {
		return errors.New("the proof is not complete")
	}
	return nil
}

// tick counts work, and asks now and then whether to stop.
func (c *Checker) tick(work int) error {
	if c.work += work; c.work < 1<<13 {
		return nil
	}
	c.work = 0
	return c.stop(0)
}

// step returns what is left to show after a step for a goal.
func (c *Checker) step(s Step, g goal) ([]goal, error) {
	if (s.Rule == Avoid || s.Rule == Choose) != (g.inside != nil) {
		return nil, errors.New("the rule is not for this goal")
	}
	switch s.Rule {
	case Never:
		// This is the second half of point 1.
		if !slices.ContainsFunc(g.problem, func(w want) bool {
			return w.term == constant(!w.value) || slices.Contains(g.problem, want{w.term, !w.value})
		}) && !hasNote(g.notes, func(w want) bool { return slices.Contains(g.problem, w) }) {
			return nil, errors.New("the problem is not done")
		}
		return nil, c.tick(len(g.notes))
	case Either:
		return c.either(s.On, g)
	case Steady:
		return c.steady(s.On, g)
	case Settle:
		return c.settle(g)
	case Paths:
		return c.paths(s, g.problem)
	case Avoid:
		return g.inside.avoid(s)
	case Choose:
		return g.inside.choose(s.On)
	}
	return nil, errors.New("there is no such rule")
}

// either returns the cases of an "or" that should be true, or of an "and" that should be false. It can be below eventually, or always. If the rest of the problem demands all that one of the cases does, the rest alone is left. This is point 1.
func (c *Checker) either(on *Formula, g goal) (cases []goal, err error) {
	at := c.find(on, g.problem)
	if at < 0 {
		return nil, errors.New("the problem has no such formula")
	}
	w := g.problem[at]
	op, around := OpOr, OpEventually
	if !w.value {
		op, around = OpAnd, OpAlways
	}
	parts, below := c.list[w.term], c.list[w.term].op == around
	if below {
		parts = c.list[parts.args[0]]
	}
	if parts.op != op {
		return nil, errors.New("the formula has no cases")
	}
	rest, notes := slices.Delete(slices.Clone(g.problem), at, at+1), slices.Clone(g.notes)
	for _, a := range parts.args {
		if err := c.tick(len(g.problem)); err != nil {
			return nil, err
		}
		if below {
			a = c.simplified(around, []int{a})
		}
		part := c.flatten(want{a, w.value})
		if hasAll(part, func(p want) bool { return slices.Contains(rest, p) }) {
			return []goal{{problem: rest, notes: g.notes}}, nil
		}
		// This case is about the behaviors for which none of the cases before it is true.
		cases = append(cases, goal{problem: c.flatten(slices.Concat(rest, part)...), notes: notes})
		notes = append(notes, part)
	}
	return cases, nil
}

// steady returns the case in which a steady formula is true, and the one in which it is false. This is point 1.
func (c *Checker) steady(on *Formula, g goal) (cases []goal, err error) {
	if on == nil || !c.list[c.of(on)].steady {
		return nil, errors.New("the formula is not steady")
	}
	old := c.of(on)
	for _, value := range []bool{true, false} {
		next, done := []want{{old, value}}, map[int]int{}
		for _, w := range g.problem {
			next = append(next, want{c.replace(w.term, old, value, done), w.value})
		}
		if err := c.tick(len(done)); err != nil {
			return nil, err
		}
		cases = append(cases, goal{problem: c.flatten(next...), notes: g.notes})
	}
	return cases, nil
}

// hasNote reports whether a problem or a condition has all formulas of a note, and so is shown elsewhere. has says whether it has one.
func hasNote(notes [][]want, has func(w want) bool) bool {
	return slices.ContainsFunc(notes, func(note []want) bool { return hasAll(note, has) })
}

func hasAll(all []want, has func(w want) bool) bool {
	return !slices.ContainsFunc(all, func(w want) bool { return !has(w) })
}

// find returns the place of a formula in a list, or -1.
func (c *Checker) find(on *Formula, in []want) int {
	if on == nil {
		return -1
	}
	return slices.IndexFunc(in, func(w want) bool { return w.term == c.of(on) })
}
