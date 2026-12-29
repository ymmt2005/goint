package temporal

import "slices"

// Want is a formula with the value that it should have at the first place.
type Want struct {
	Formula *Formula
	Value   bool
}

// Goal is what a proof must show next.
type Goal struct {
	Problem []Want
	// Nodes is how many nodes the goal is about, if it is about nodes. Then Marks says how many marks there are, and Or has the formulas for Choose.
	Nodes, Marks int
	Or           []*Formula
}

// Open is what a proof must show at some time.
type Open struct {
	checker *Checker
	open    []goal
}

func (c *Checker) Open() Open { return Open{c, slices.Clone(c.open)} }

// Reopen goes back to an earlier time.
func (c *Checker) Reopen(o Open) { c.open = slices.Clone(o.open) }

func (o Open) Len() int { return len(o.open) }

// Last returns the goal for which the next step is.
func (o Open) Last() (g Goal) {
	last := o.open[len(o.open)-1]
	if i := last.inside; i != nil {
		g.Nodes, g.Marks = len(i.set), len(i.parts)+len(i.often)
		for _, w := range i.condition.or {
			g.Or = append(g.Or, o.checker.formula(w.term))
		}
		return g
	}
	return Goal{Problem: o.wants(last.problem)}
}

// Problems returns all goals, which must be problems.
func (o Open) Problems() (all [][]Want) {
	for _, g := range o.open {
		all = append(all, o.wants(g.problem))
	}
	return all
}

func (o Open) wants(problem []want) []Want {
	all := []Want{}
	for _, w := range problem {
		all = append(all, Want{o.checker.formula(w.term), w.value})
	}
	return all
}

// formula returns a term as a formula. Terms can share their parts, and formulas do as well.
func (c *Checker) formula(id int) *Formula {
	done := map[int]*Formula{}
	var of func(id int) *Formula
	of = func(id int) *Formula {
		f := done[id]
		if f == nil {
			t := c.list[id]
			f = &Formula{Op: t.op, Cond: t.cond}
			for _, a := range t.args {
				f.Args = append(f.Args, of(a))
			}
			done[id] = f
		}
		return f
	}
	return of(id)
}

// Settled returns a steady formula that always has the same value as f, if the checker finds one.
func Settled(g *Graph, f *Formula) (steady *Formula, err error) {
	c := NewChecker(g, f, func(int) error { return nil })
	// This goes through the graph.
	if _, err := c.settle(goal{}); err != nil {
		return nil, err
	}
	if id, ok := c.settled(c.of(f), map[int]int{}); ok {
		return c.formula(id), nil
	}
	return nil, nil
}
