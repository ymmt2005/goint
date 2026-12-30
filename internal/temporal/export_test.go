package temporal

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
)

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

// Text says what a step has left to show: the goals from a number on, the next one first. If there are none, it is about the goal that is next now. proofs/Main.lean writes the same.
func (o Open) Text(from int) string {
	var all []string
	from = max(0, min(from, len(o.open)-1))
	for _, g := range slices.Backward(o.open[from:]) {
		all = append(all, o.text(g))
	}
	return strings.Join(all, "; ")
}

func (o Open) text(g goal) string {
	wants := func(all []want) string {
		var texts []string
		for _, w := range o.wants(all) {
			texts = append(texts, fmt.Sprintf("%v=%t", w.Formula, w.Value))
		}
		return strings.Join(texts, " ")
	}
	texts, notes := []string{"problem " + wants(g.problem)}, g.notes
	if i := g.inside; i != nil {
		list := func(has func(n int) bool, below int) string {
			var numbers []string
			for n := range below {
				if has(n) {
					numbers = append(numbers, fmt.Sprint(n))
				}
			}
			return "[" + strings.Join(numbers, ", ") + "]"
		}
		marks := len(i.parts) + len(i.often)
		nodes := list(func(n int) bool { return slices.Contains(i.set, uint32(n)) }, i.graph.Len()<<len(i.parts))
		texts = []string{fmt.Sprintf("inside %s steps %s yes %s no %s or %s", nodes, i.stepsText(func(s Set) string { return list(s.Has, marks) }), list(i.condition.yes.Has, marks), list(i.condition.no.Has, marks), wants(i.condition.or))}
		notes = i.notes
	}
	for _, note := range notes {
		texts = append(texts, wants(note))
	}
	return strings.Join(texts, " | ")
}

// stepsText has the steps that are left between the nodes, with their marks.
func (i *inside) stepsText(marks func(Set) string) string {
	type step struct {
		from, to uint32
		marks    string
	}
	var all []step
	free := len(i.parts)
	for _, v := range i.set {
		add := func(state, kind uint32) {
			at := i.rule(kind, v&(1<<free-1))
			r := i.rules[at]
			if !r.allowed || i.marksOf(at).Meets(i.without) {
				return
			}
			for _, w := range i.set {
				if w>>free == state && w&(1<<free-1)&^r.free == r.ones {
					all = append(all, step{v, w, marks(i.marksOf(at))})
				}
			}
		}
		add(v>>free, i.graph.Stay[v>>free])
		to, kinds := i.graph.Steps(v >> free)
		for j, state := range to {
			add(state, kinds[j])
		}
	}
	slices.SortStableFunc(all, func(a, b step) int { return cmp.Or(cmp.Compare(a.from, b.from), cmp.Compare(a.to, b.to)) })
	var texts []string
	// A step to the same state can be there twice.
	for _, s := range slices.Compact(all) {
		texts = append(texts, fmt.Sprintf("%d>%d%s", s.from, s.to, s.marks))
	}
	return strings.Join(texts, " ")
}
