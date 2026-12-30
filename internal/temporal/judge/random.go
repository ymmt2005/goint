package judge

import (
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// Conditions is how many conditions there are. The first one is about the state, so it is the same for all steps from a state. Only this one can be outside of all temporal operators.
const Conditions = 4

// Steps is a graph that is easy to write and to change: the initial states, and the conditions of each step as bits, or -1 if there is no step.
type Steps struct {
	Initial []uint32
	Kinds   [][]int
}

// Graph returns the graph of these steps.
func (s *Steps) Graph() *temporal.Graph {
	g := &temporal.Graph{Initial: s.Initial, True: Kinds(Conditions)}
	for from, row := range s.Kinds {
		var steps []uint32
		for to, kind := range row {
			// A step that leads to the same state can also be in the list.
			if kind >= 0 && (to != from || kind%2 != 0) {
				steps = append(steps, uint32(to), uint32(kind))
			}
		}
		Add(g, uint32(row[from]), steps...)
	}
	return g
}

// Add adds the next state to a graph. stay is the kind of the step in which nothing happens, and steps has the state and the kind of each other step.
func Add(g *temporal.Graph, stay uint32, steps ...uint32) {
	if len(g.Stay)%temporal.Chunk == 0 {
		g.To, g.Kinds = append(g.To, nil), append(g.Kinds, nil)
	}
	last := len(g.To) - 1
	for i := 0; i < len(steps); i += 2 {
		g.To[last], g.Kinds[last] = append(g.To[last], steps[i]), append(g.Kinds[last], steps[i+1])
	}
	g.Stay, g.End = append(g.Stay, stay), append(g.End, uint32(len(g.To[last])))
}

// Kinds returns a kind for each set of conditions. The bits of its number are the conditions that are true.
func Kinds(conditions int) (all []temporal.Set) {
	for kind := range 1 << conditions {
		set := temporal.NewSet(conditions)
		for c := range conditions {
			if kind>>c&1 != 0 {
				set.Add(c)
			}
		}
		all = append(all, set)
	}
	return all
}

// Choices make graphs and formulas. They are random numbers, or the bytes of a fuzzing engine, which can then change one choice after another.
type Choices interface{ IntN(n int) int }

// Bytes are choices. After the last one, all choices are 0.
type Bytes []byte

func (b *Bytes) IntN(n int) int {
	if len(*b) == 0 {
		return 0
	}
	i := int((*b)[0])
	*b = (*b)[1:]
	if n > 256 && len(*b) > 0 {
		i, *b = i<<8|int((*b)[0]), (*b)[1:]
	}
	return i % n
}

// RandomSteps returns a graph. density is how many of 100 possible steps it has.
func RandomSteps(c Choices, states, density int) *Steps {
	s := &Steps{Kinds: make([][]int, states)}
	for from := range s.Kinds {
		about := c.IntN(2)
		for to := range states {
			kind := -1
			if to == from || c.IntN(100) < density {
				kind = c.IntN(1<<(Conditions-1))<<1 | about
			}
			s.Kinds[from] = append(s.Kinds[from], kind)
		}
	}
	for i := range 1 + c.IntN(min(states, 2)) {
		s.Initial = append(s.Initial, uint32(i))
	}
	return s
}

// RandomFormula returns a formula. below says whether it is below a temporal operator. made are formulas that it can use again.
func RandomFormula(c Choices, depth int, below bool, made *[]*temporal.Formula) *temporal.Formula {
	if depth == 0 {
		n := 1
		if below {
			n = Conditions
		}
		return temporal.Cond(c.IntN(n))
	}
	sub := func() *temporal.Formula { return RandomFormula(c, depth-1, below, made) }
	under := func() *temporal.Formula {
		if len(*made) > 0 && c.IntN(6) == 0 {
			return (*made)[c.IntN(len(*made))]
		}
		return RandomFormula(c, depth-1, true, made)
	}
	cond := func() *temporal.Formula { return RandomFormula(c, 0, true, made) }
	var f *temporal.Formula
	switch c.IntN(18) {
	case 0:
		return RandomFormula(c, 0, below, made)
	case 1:
		return temporal.Not(sub())
	case 2:
		return temporal.And(sub(), sub())
	case 3:
		return temporal.Or(sub(), sub(), sub())
	case 4, 5:
		return temporal.Implies(sub(), sub())
	case 6:
		return temporal.Iff(sub(), sub())
	case 7:
		return []*temporal.Formula{temporal.True, temporal.False}[c.IntN(2)]
	case 8, 9:
		f = temporal.Always(under())
	case 10, 11:
		f = temporal.Eventually(under())
	case 12:
		f = temporal.LeadsTo(under(), under())
	case 13:
		f = temporal.Infinitely(under())
	case 14:
		f = temporal.Eventually(temporal.Always(under()))
	case 15:
		f = temporal.WeakFair(cond(), cond())
	case 16:
		f = temporal.StrongFair(cond(), cond())
	default:
		return temporal.IfElse(RandomFormula(c, 0, below, made), sub(), sub())
	}
	*made = append(*made, f)
	return f
}

// RandomOften returns a formula that Often can decide: fairness and others, and sometimes condition 0 at the start, with "and", "or" and so on around them.
func RandomOften(c Choices, depth int) *temporal.Formula {
	cond := func() *temporal.Formula { return temporal.Cond(c.IntN(Conditions)) }
	if depth > 0 {
		switch a, b := RandomOften(c, depth-1), RandomOften(c, depth-1); c.IntN(7) {
		case 0, 1:
			return temporal.And(a, b)
		case 2:
			return temporal.Or(a, b)
		case 3:
			return temporal.Implies(a, b)
		case 4:
			return temporal.Not(a)
		case 5:
			return temporal.Or(a, RandomOften(c, depth-1), b)
		default:
			return temporal.Iff(a, b)
		}
	}
	switch c.IntN(6) {
	case 5:
		return temporal.Cond(0)
	case 0:
		return temporal.WeakFair(cond(), cond())
	case 1:
		return temporal.StrongFair(cond(), cond())
	case 2:
		return temporal.Eventually(temporal.Always(temporal.Or(cond(), cond())))
	case 3:
		return temporal.Eventually(temporal.Always(cond()))
	}
	return temporal.Infinitely(cond())
}

// Settle makes some of the conditions about the state, and lets some of them never come back or never go away. Sometimes, a single step or state is an exception.
func (s *Steps) Settle(c Choices) {
	for i := range Conditions {
		one := 1 << i
		// last is the value that stays, if there is one.
		last := -1
		switch c.IntN(5) {
		case 0:
			continue
		case 1, 2:
			last = 0
		case 3:
			last = one
		}
		value := make([]int, len(s.Kinds))
		for state := range value {
			value[state] = c.IntN(2) << i
		}
		for changed := last >= 0; changed; {
			changed = false
			for from, row := range s.Kinds {
				for to, kind := range row {
					if kind >= 0 && value[from] == last && value[to] != last {
						value[to], changed = last, true
					}
				}
			}
		}
		for from, row := range s.Kinds {
			for to, kind := range row {
				if kind >= 0 {
					row[to] = kind&^one | value[from]
				}
			}
		}
	}
	switch from, to := c.IntN(len(s.Kinds)), c.IntN(len(s.Kinds)); c.IntN(4) {
	case 0:
		if s.Kinds[from][to] >= 0 {
			// Condition 0 stays about the state.
			s.Kinds[from][to] ^= 2 << c.IntN(Conditions-1)
		}
	case 1:
		one := 1 << c.IntN(Conditions)
		for to, kind := range s.Kinds[from] {
			if kind >= 0 {
				s.Kinds[from][to] ^= one
			}
		}
	}
}

// RandomCases returns a formula with several assumptions that have cases, such as that a process is fair if it never crashes.
func RandomCases(c Choices) *temporal.Formula {
	cond := func(n int) *temporal.Formula {
		f := temporal.Cond(c.IntN(n))
		switch c.IntN(6) {
		case 0:
			return temporal.Not(f)
		case 1:
			return temporal.Or(f, temporal.Cond(c.IntN(n)))
		case 2:
			return temporal.Iff(f, temporal.Cond(c.IntN(n)))
		}
		return f
	}
	one := func() *temporal.Formula { return cond(Conditions) }
	var part func(depth int) *temporal.Formula
	part = func(depth int) *temporal.Formula {
		switch c.IntN(9) {
		case 0, 1:
			return temporal.Always(one())
		case 2, 3:
			return temporal.Eventually(one())
		case 4:
			return cond(1)
		case 5:
			return temporal.StrongFair(one(), one())
		case 6:
			return temporal.WeakFair(one(), one())
		case 7:
			if depth == 0 {
				return temporal.LeadsTo(one(), one())
			}
			return temporal.Iff(part(depth-1), part(depth-1))
		}
		if depth == 0 {
			return temporal.Not(temporal.Always(one()))
		}
		return temporal.And(part(depth-1), part(depth-1))
	}
	var all []*temporal.Formula
	for range 2 + c.IntN(2) {
		all = append(all, temporal.Or(part(1), part(0)))
	}
	f := temporal.Implies(temporal.And(all...), part(1))
	if c.IntN(3) == 0 {
		f = temporal.And(f, temporal.Implies(all[0], part(0)))
	}
	return f
}

// Small makes a small graph and a formula.
func Small(c Choices) (*Steps, *temporal.Formula) {
	s := RandomSteps(c, 1+c.IntN(4), 40)
	switch c.IntN(5) {
	case 0:
		return s, RandomOften(c, 1+c.IntN(3))
	case 1:
		// Some conditions never come back, so the rule "settle" has something to do.
		s.Settle(c)
		return s, RandomCases(c)
	}
	return s, RandomFormula(c, 1+c.IntN(4), false, new([]*temporal.Formula))
}

// Damage changes one step of a proof a little. It shares nothing with the old one that it changes.
func Damage(c Choices, proof []temporal.Step) []temporal.Step {
	proof = slices.Clone(proof)
	i := c.IntN(len(proof))
	s := &proof[i]
	switch what := c.IntN(12); {
	case what == 0:
		return slices.Delete(proof, i, i+1)
	case what == 1:
		return slices.Insert(proof, i, *s)
	case what == 2:
		j := c.IntN(len(proof))
		proof[i], proof[j] = proof[j], proof[i]
	case what == 3:
		s.Rule = temporal.Rule(c.IntN(int(temporal.Choose) + 2))
	case what == 4 && s.On != nil:
		s.On = Change(c, s.On)
	case what == 5:
		// This changes a mark, or the number of words, or takes all marks away.
		if c.IntN(4) == 0 {
			s.Marks = make(temporal.Set, len(s.Marks))
			break
		}
		s.Marks = append(slices.Clone(s.Marks), make(temporal.Set, max(0, 1+c.IntN(8)/7-len(s.Marks)))...)
		s.Marks[c.IntN(len(s.Marks))] ^= 1 << c.IntN(6)
	case what < 9 && s.Nodes != nil:
		// This takes a formula away, adds one, or moves one to another list.
		d := *s.Nodes
		s.Nodes = &d
		lists := []*[]*temporal.Formula{&d.Parts, &d.Fixed, &d.Often}
		from, to := lists[c.IntN(3)], lists[c.IntN(3)]
		if len(*from) == 0 {
			break
		}
		j := c.IntN(len(*from))
		f := (*from)[j]
		if c.IntN(3) > 0 {
			*from = slices.Delete(slices.Clone(*from), j, j+1)
		}
		if c.IntN(3) > 0 {
			*to = slices.Insert(slices.Clone(*to), c.IntN(len(*to)+1), f)
		}
	default:
		s.Number = damageNumber(c, s.Number)
	}
	return proof
}

func damageNumber(c Choices, number []uint32) []uint32 {
	number = slices.Clone(number)
	if len(number) == 0 {
		return number
	}
	switch i := c.IntN(len(number)); c.IntN(5) {
	case 4:
		// This is one too many, or one too few.
		return slices.Concat(number, number[:1])[:len(number)+1-2*c.IntN(2)]
	case 0:
		number[i] = 0
	case 1:
		number[i]++
	case 2:
		number[i] = number[c.IntN(len(number))]
	default:
		for j := range number {
			number[j] = min(number[j], uint32(1+c.IntN(4)))
		}
	}
	return number
}

// Change returns a formula with a change in one place.
func Change(c Choices, f *temporal.Formula) *temporal.Formula {
	n := *f
	if len(f.Args) > 0 && c.IntN(3) > 0 {
		n.Args = slices.Clone(f.Args)
		i := c.IntN(len(n.Args))
		n.Args[i] = Change(c, n.Args[i])
		return &n
	}
	switch f.Op {
	case temporal.OpCond:
		return temporal.Not(f)
	case temporal.OpAnd:
		n.Op = temporal.OpOr
	case temporal.OpOr:
		n.Op = temporal.OpAnd
	case temporal.OpAlways:
		n.Op = temporal.OpEventually
	case temporal.OpEventually:
		n.Op = temporal.OpAlways
	case temporal.OpNot:
		return f.Args[0]
	}
	return &n
}

// Wide returns a graph and a formula with the same answer, but with more marks: some of the new ones must occur infinitely often, some must not, and some are in an "or". So the marks of the formula come to any place in a word, or into several ones.
func Wide(c Choices, s *Steps, f *temporal.Formula, more int) (*temporal.Graph, *temporal.Formula) {
	g := s.Graph()
	conditions := Conditions
	// always returns a new condition that has the same value everywhere.
	always := func(value bool) *temporal.Formula {
		for i, set := range g.True {
			if conditions%64 == 0 {
				set = append(set, 0)
				g.True[i] = set
			}
			if value {
				set.Add(conditions)
			}
		}
		conditions++
		return temporal.Cond(conditions - 1)
	}
	var fair []*temporal.Formula
	for len(fair) < more {
		switch c.IntN(5) {
		case 0:
			fair = append(fair, temporal.Eventually(temporal.Always(always(true))))
		case 1:
			fair = append(fair, temporal.StrongFair(always(false), always(false)))
		case 2:
			fair = append(fair, temporal.StrongFair(temporal.Cond(c.IntN(Conditions)), always(true)))
		default:
			fair = append(fair, temporal.Infinitely(always(true)))
		}
	}
	at := c.IntN(more + 1)
	return g, temporal.Implies(temporal.And(fair[:at]...), temporal.Implies(temporal.And(fair[at:]...), f))
}
