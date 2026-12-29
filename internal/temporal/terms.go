package temporal

import (
	"fmt"
	"slices"
)

// terms has simplified formulas. Each has a number, which is higher than those of its parts, and two that are the same have the same one.
type terms struct {
	list []term
	// ids has the number of each term, and known that of each formula.
	ids   map[string]int
	known map[*Formula]int
	// seen is for below, which counts its calls.
	seen  []int
	calls int
}

// term is a simplified formula. Its parts are other terms, by their numbers.
type term struct {
	op   Op
	args []int
	cond int
	// steady terms are true at all places of a behavior or at none.
	steady bool
	// temporal terms have a temporal operator.
	temporal bool
}

// isPart reports whether a term begins with a temporal operator.
func (t *term) isPart() bool { return t.op == OpAlways || t.op == OpEventually }

// want is a term with the value that it should have.
type want struct {
	term  int
	value bool
}

func newTerms() *terms {
	t := &terms{ids: map[string]int{}, known: map[*Formula]int{}}
	t.intern(OpOr, 0, nil)
	t.intern(OpAnd, 0, nil)
	return t
}

// constant returns the term for false, which is an "or" without parts, or for true.
func constant(v bool) int {
	if v {
		return 1
	}
	return 0
}

func key(op Op, cond int, args []int) string { return fmt.Sprint(op, cond, args) }

func (t *terms) intern(op Op, cond int, args []int) int {
	key := key(op, cond, args)
	id, ok := t.ids[key]
	if ok {
		return id
	}
	n := term{op: op, cond: cond, args: args, steady: op != OpCond}
	for _, a := range args {
		n.steady, n.temporal = n.steady && t.list[a].steady, n.temporal || t.list[a].temporal
	}
	if n.isPart() {
		// Simplifying has made one of always(always(a)), so this is always(eventually(a)) or eventually(always(a)).
		inner := t.list[args[0]].op
		n.steady, n.temporal = inner == OpAlways || inner == OpEventually, true
	}
	id = len(t.list)
	t.ids[key], t.list = id, append(t.list, n)
	return id
}

// forget forgets all terms but the first ones.
func (t *terms) forget(size int) {
	if size == len(t.list) {
		return
	}
	for _, n := range t.list[size:] {
		delete(t.ids, key(n.op, n.cond, n.args))
	}
	clear(t.list[size:])
	t.list = t.list[:size]
	// This is work for the next step, but no mistake.
	clear(t.known)
}

// simplified returns the term for an operator.
func (t *terms) simplified(op Op, args []int) int {
	switch op {
	case OpNot:
		switch a := args[0]; {
		case a == constant(true) || a == constant(false):
			return constant(a == constant(false))
		case t.list[a].op == OpNot:
			return t.list[a].args[0]
		}
	case OpAnd, OpOr:
		// neutral changes nothing, and decides makes all others unnecessary.
		neutral, decides := constant(op == OpAnd), constant(op == OpOr)
		if slices.Contains(args, decides) {
			return decides
		}
		args = slices.DeleteFunc(slices.Clone(args), func(a int) bool { return a == neutral })
		if len(args) == 1 {
			return args[0]
		}
	default:
		switch a := t.list[args[0]]; {
		case a.steady || a.op == op:
			return args[0]
		case a.op == OpNot && op == OpAlways:
			return t.simplified(OpNot, []int{t.simplified(OpEventually, a.args)})
		case a.op == OpNot:
			return t.simplified(OpNot, []int{t.simplified(OpAlways, a.args)})
		}
	}
	return t.intern(op, 0, args)
}

// of returns the term of a formula.
func (t *terms) of(f *Formula) int {
	id, ok := t.known[f]
	if ok {
		return id
	}
	if f.Op == OpCond {
		id = t.intern(OpCond, f.Cond, nil)
	} else {
		var args []int
		for _, a := range f.Args {
			args = append(args, t.of(a))
		}
		id = t.simplified(f.Op, args)
	}
	t.known[f] = id
	return id
}

// replace returns a term with a constant in place of another term.
func (t *terms) replace(id, old int, by bool, done map[int]int) int {
	if id == old {
		return constant(by)
	}
	if len(t.list[id].args) == 0 {
		return id
	}
	if n, ok := done[id]; ok {
		return n
	}
	var args []int
	for _, a := range t.list[id].args {
		args = append(args, t.replace(a, old, by, done))
	}
	done[id] = t.simplified(t.list[id].op, args)
	return done[id]
}

// flatten returns the problem that some terms should have their values: "not" is gone, an "and" that should be true is its parts, and so is an "or" that should be false. Nothing is there twice.
func (t *terms) flatten(wants ...want) (problem []want) {
	seen := map[want]bool{}
	var add func(w want)
	add = func(w want) {
		if seen[w] {
			return
		}
		seen[w] = true
		switch n := t.list[w.term]; {
		case n.op == OpNot:
			add(want{n.args[0], !w.value})
		case n.op == OpAnd && w.value || n.op == OpOr && !w.value:
			for _, a := range n.args {
				add(want{a, w.value})
			}
		default:
			problem = append(problem, w)
		}
	}
	for _, w := range wants {
		add(w)
	}
	return problem
}
