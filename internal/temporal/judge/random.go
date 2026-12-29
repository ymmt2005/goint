package judge

import "github.com/ymmt2005/goint/internal/temporal"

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
	any := func() *temporal.Formula { return cond(Conditions) }
	var part func(depth int) *temporal.Formula
	part = func(depth int) *temporal.Formula {
		switch c.IntN(9) {
		case 0, 1:
			return temporal.Always(any())
		case 2, 3:
			return temporal.Eventually(any())
		case 4:
			return cond(1)
		case 5:
			return temporal.StrongFair(any(), any())
		case 6:
			return temporal.WeakFair(any(), any())
		case 7:
			if depth == 0 {
				return temporal.LeadsTo(any(), any())
			}
			return temporal.Iff(part(depth-1), part(depth-1))
		}
		if depth == 0 {
			return temporal.Not(temporal.Always(any()))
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
