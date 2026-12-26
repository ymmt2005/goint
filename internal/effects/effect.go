package effects

import (
	"cmp"
	"maps"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// kind is a way in which an expression can use a variable of the state.
type kind int

const (
	read kind = iota
	// temporal is a use over more than one state, such as in next(x).
	temporal
	update
	kinds
)

// atom is a variable of the state, or a symbol for the variables that a parameter brings in one way. There is only one atom
// for each of these, so two are the same if the pointers are.
type atom struct {
	atomKey
	id int
}

type atomKey struct {
	// decl and at are the variable, and the copy of the module that has it.
	decl *syntax.Decl
	at   *copyOf
	// param is the parameter, and kind the way. If the parameter is an operator, call is one of its calls.
	param *syntax.Param
	call  *call
	kind  kind
}

// copyOf is a copy of a module that an instance makes. It is nil outside instances.
type copyOf struct {
	parent *copyOf
	inst   *syntax.Decl
}

// call is a call of an operator that is a parameter.
type call struct{ args []*effect }

// set is a set of atoms in the order of their ids.
type set []*atom

func union(sets ...set) set {
	var out set
	for _, s := range sets {
		if len(out) == 0 {
			out = s
		} else if len(s) > 0 {
			out = slices.Concat(out, s)
			slices.SortFunc(out, func(a, b *atom) int { return cmp.Compare(a.id, b.id) })
			out = slices.Compact(out)
		}
	}
	return out
}

func (s set) has(a *atom) bool {
	_, ok := slices.BinarySearchFunc(s, a.id, func(a *atom, id int) int { return cmp.Compare(a.id, id) })
	return ok
}

// open reports whether the set has a symbol.
func (s set) open() bool {
	return slices.ContainsFunc(s, func(a *atom) bool { return a.param != nil })
}

// variables returns the atoms that are variables of the state.
func (s set) variables() set {
	return slices.DeleteFunc(slices.Clone(s), func(a *atom) bool { return a.param != nil })
}

func (s set) String() string {
	var names []string
	for _, a := range s.variables() {
		name := a.decl.Name
		for c := a.at; c != nil; c = c.parent {
			if c.inst.As != "" {
				name = c.inst.As + "::" + name
			}
		}
		names = append(names, name)
	}
	if len(names) == 0 {
		return "no variable"
	}
	slices.Sort(names)
	return strings.Join(names, ", ")
}

// effect is what an expression does with the state, or an operator.
type effect struct {
	sets [kinds]set
	// op is nil for a value.
	op *operator
	// unknown is true after a mistake. It fits everywhere, so that there are no more errors.
	unknown bool
}

// operator is one of three things: a lambda, a built-in operator, or a parameter.
type operator struct {
	params []syntax.Param
	// result has symbols for the parameters, and also for those of the definitions around the lambda.
	result *effect
	needs  []*need

	builtin string
	param   *syntax.Param
}

// need is a condition that has symbols, so that only a call can tell whether it is true.
type need struct {
	what what
	kind kind
	sets []set
	// span is the expression that needs it, and op its operator.
	span syntax.Span
	op   string
}

type what int

const (
	// equal is for the branches of an action, which have to update the same variables.
	equal what = iota
	// distinct is for the parts of all, which cannot update a variable twice.
	distinct
	// none is for an argument that cannot use the state in this way.
	none
)

var pure = &effect{}

func (e *effect) open() bool {
	return e.op != nil || slices.ContainsFunc(e.sets[:], set.open)
}

// table makes the atoms.
type table struct {
	atoms  map[atomKey]*atom
	copies map[copyOf]*copyOf
	// calls has the calls of each parameter.
	calls map[*syntax.Param][]*call
	// renamed has the other names for the parameters of a lambda, by the first of them, and origin the parameter of the source for each.
	renamed map[*syntax.Param][]syntax.Param
	origin  map[*syntax.Param]*syntax.Param
}

// rename returns new parameters in place of those of a lambda. They are always the same, so that equal effects stay equal.
func (t *table) rename(params []syntax.Param) []syntax.Param {
	out := t.renamed[&params[0]]
	if out == nil {
		out = slices.Clone(params)
		t.renamed[&params[0]] = out
		for i := range params {
			t.origin[&out[i]] = cmp.Or(t.origin[&params[i]], &params[i])
		}
	}
	return out
}

func (t *table) atom(k atomKey) *atom {
	a := t.atoms[k]
	if a == nil {
		a = &atom{k, len(t.atoms)}
		t.atoms[k] = a
	}
	return a
}

func (t *table) copy(parent *copyOf, inst *syntax.Decl) *copyOf {
	k := copyOf{parent, inst}
	if t.copies[k] == nil {
		t.copies[k] = &k
	}
	return t.copies[k]
}

// symbol is the effect of a parameter, or of one of its calls.
func (t *table) symbol(p *syntax.Param, c *call) *effect {
	out := &effect{}
	for k := range kinds {
		out.sets[k] = set{t.atom(atomKey{param: p, call: c, kind: k})}
	}
	return out
}

func (t *table) call(p *syntax.Param, args []*effect) *call {
	for _, c := range t.calls[p] {
		if slices.EqualFunc(c.args, args, same) {
			return c
		}
	}
	c := &call{args}
	t.calls[p] = append(t.calls[p], c)
	return c
}

// same reports whether two effects are equal. A call makes a copy of an operator in it each time, so it compares the parts.
func same(a, b *effect) bool {
	return a == b || a.unknown == b.unknown && slices.EqualFunc(a.sets[:], b.sets[:], slices.Equal) && sameOperator(a.op, b.op)
}

func sameOperator(a, b *operator) bool {
	if a == b || a == nil || b == nil {
		return a == b
	}
	return a.builtin == b.builtin && a.param == b.param && slices.EqualFunc(a.needs, b.needs, sameNeed) &&
		(a.result == nil) == (b.result == nil) &&
		(a.result == nil || len(a.params) == len(b.params) && (len(a.params) == 0 || &a.params[0] == &b.params[0]) && same(a.result, b.result))
}

// sameNeed reports whether one of two conditions is enough.
func sameNeed(a, b *need) bool {
	return a.what == b.what && a.kind == b.kind && slices.EqualFunc(a.sets, b.sets, slices.Equal)
}

// change is what to put in place of the atoms of an effect: arguments for parameters, or variables of an instance for
// those of a module.
type change struct {
	c    *checker
	args map[*syntax.Param]*effect
	inst []*syntax.Decl
	// span is the call.
	span syntax.Span
	done map[*atom]set
	// calls has what becomes of the calls of parameters. Each has three atoms, but the work is done once.
	calls map[*call]*effect
	// unknown is true if something unknown came in, so that nothing is known about the result.
	unknown bool
}

func (ch *change) effect(e *effect) *effect {
	if e.op == nil {
		if s := e.sets[read]; len(s) == 1 && s[0].param != nil && s[0].call == nil && ch.args[s[0].param] != nil &&
			same(e, ch.c.table.symbol(s[0].param, nil)) {
			// This is the parameter itself, which can be an operator.
			return ch.args[s[0].param]
		}
		out := &effect{unknown: e.unknown}
		for k, s := range e.sets {
			out.sets[k] = ch.set(s)
		}
		return out
	}
	op := e.op
	if op.param != nil {
		if a := ch.args[op.param]; a != nil {
			return a
		}
		return e
	}
	if op.builtin != "" {
		return e
	}
	return &effect{op: ch.lambda(op)}
}

// lambda replaces what a lambda has from outside. Its own parameters stay, but they get new names if an argument has the
// same ones. This happens when a lambda gets into another copy of itself, as in wrap(f, a => wrap(g, b => a and b)).
func (ch *change) lambda(op *operator) *operator {
	c := ch.c
	inner := &change{c: c, args: maps.Clone(ch.args), inst: ch.inst, span: ch.span, done: map[*atom]set{}, calls: map[*call]*effect{}}
	for i := range op.params {
		delete(inner.args, &op.params[i])
	}
	taken := func(params []syntax.Param) bool {
		f := finder{params, map[*call]bool{}}
		for _, a := range inner.args {
			if f.in(a) {
				return true
			}
		}
		// The lambda can be inside another one that has got the new names before.
		return len(params) > 0 && &params[0] != &op.params[0] && f.in(&effect{op: op})
	}
	params := op.params
	for taken(params) {
		params = c.table.rename(params)
	}
	if len(params) > 0 && &params[0] != &op.params[0] {
		if inner.args == nil {
			inner.args = map[*syntax.Param]*effect{}
		}
		for i := range params {
			inner.args[&op.params[i]] = c.parameter(&params[i])
		}
	}

	// Calls in the lambda can give new conditions, which belong to it, since they can have its parameters.
	outer := c.needs
	c.needs = nil
	defer func() { c.needs = outer }()
	result := inner.effect(op.result)
	for _, n := range op.needs {
		c.keep(inner.need(n))
	}
	ch.unknown = ch.unknown || inner.unknown
	return &operator{params: params, result: result, needs: c.needs}
}

// finder looks for symbols of some parameters.
type finder struct {
	params []syntax.Param
	seen   map[*call]bool
}

func (f *finder) is(p *syntax.Param) bool {
	for i := range f.params {
		if p == &f.params[i] {
			return true
		}
	}
	return false
}

// in reports whether an effect has such a symbol.
func (f *finder) in(e *effect) bool {
	if op := e.op; op != nil {
		return f.is(op.param) || op.result != nil && f.in(op.result) ||
			slices.ContainsFunc(op.needs, func(n *need) bool { return slices.ContainsFunc(n.sets, f.inSet) })
	}
	return slices.ContainsFunc(e.sets[:], f.inSet)
}

func (f *finder) inSet(s set) bool {
	return slices.ContainsFunc(s, func(a *atom) bool {
		if f.is(a.param) {
			return true
		}
		if a.call == nil || f.seen[a.call] {
			return false
		}
		f.seen[a.call] = true
		return slices.ContainsFunc(a.call.args, f.in)
	})
}

func (ch *change) need(n *need) *need {
	out := *n
	out.sets = make([]set, len(n.sets))
	for i, s := range n.sets {
		out.sets[i] = ch.set(s)
	}
	return &out
}

func (ch *change) set(s set) set {
	if len(s) == 0 || len(ch.inst) == 0 && !s.open() {
		return s
	}
	parts := make([]set, len(s))
	for i, a := range s {
		if _, ok := ch.done[a]; !ok {
			ch.done[a] = ch.atom(a)
		}
		parts[i] = ch.done[a]
	}
	return union(parts...)
}

func (ch *change) atom(a *atom) set {
	t := &ch.c.table
	if a.param == nil {
		k := a.atomKey
		var insts []*syntax.Decl
		for c := a.at; c != nil; c = c.parent {
			insts = append(insts, c.inst)
		}
		slices.Reverse(insts)
		k.at = nil
		for _, d := range slices.Concat(ch.inst, insts) {
			k.at = t.copy(k.at, d)
		}
		return set{t.atom(k)}
	}
	arg := ch.args[a.param]
	if arg != nil && arg.unknown {
		ch.unknown = true
		return nil
	}
	if a.call == nil {
		if arg == nil {
			return set{a}
		}
		if arg.op != nil {
			ch.c.fail(ch.span, "QNT000", "an operator cannot be an argument here, since it would be a part of a value")
		}
		return arg.sets[a.kind]
	}
	if ch.calls[a.call] == nil {
		ch.calls[a.call] = ch.call(a.param, a.call)
	}
	return ch.calls[a.call].sets[a.kind]
}

// call replaces what a call of a parameter has, and the parameter itself if there is an argument for it.
func (ch *change) call(p *syntax.Param, old *call) *effect {
	args := make([]*effect, len(old.args))
	for i, e := range old.args {
		args[i] = ch.effect(e)
	}
	if ch.unknown {
		return &effect{unknown: true}
	}
	arg := ch.args[p]
	if arg == nil {
		return ch.c.table.symbol(p, ch.c.table.call(p, args))
	}
	out := ch.c.apply(arg, args, ch.span)
	ch.unknown = out.unknown
	return out
}
