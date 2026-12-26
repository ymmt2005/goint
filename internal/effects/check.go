// Package effects finds out which variables of the state every expression reads and updates, and refuses a spec that does
// this in a wrong way: with branches of an action that update different variables, two updates of a variable in one step, or a
// definition that does more than its qualifier says.
//
// The verdicts are those of Quint, but the algorithm is another one. Quint compares sets of variables by unification, which
// cannot solve every such equation. Here, the effect of an operator has symbols for its parameters, and a call puts
// the arguments in their place. An equation that still has symbols is part of the effect, and each call checks it.
package effects

import (
	"cmp"
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// Check checks the effects in all modules, and in the conditions. If the error is of the type syntax.Errors, the spec has
// mistakes.
func Check(p *resolve.Program, info *types.Info) error {
	c := &checker{
		p: p, info: info,
		table: table{map[atomKey]*atom{}, map[copyOf]*copyOf{}, map[*syntax.Param][]*call{}, map[*syntax.Param][]syntax.Param{}, map[*syntax.Param]*syntax.Param{}},
		decls: map[*syntax.Decl]*effect{},
	}
	for _, m := range p.Modules {
		for _, d := range m.Decls {
			c.decl(d)
		}
	}
	for _, cond := range p.Conditions {
		c.condition(cond)
	}
	if len(c.errs) > 0 {
		return p.SortErrors(c.errs)
	}
	return nil
}

type checker struct {
	p     *resolve.Program
	info  *types.Info
	table table
	decls map[*syntax.Decl]*effect
	errs  syntax.Errors

	// scope is what belongs to the definition or the lambda that is checked now.
	scope
}

type scope struct {
	// needs are the conditions that depend on its parameters.
	needs []*need
	// def is the definition. It is nil in a condition.
	def *syntax.Decl
	// asTemporal is the first call in the definition that makes something temporal of an action.
	asTemporal *syntax.Expr
}

func (c *checker) fail(at syntax.Span, code, format string, args ...any) {
	panic(&syntax.Error{Span: at, Code: code, Msg: fmt.Sprintf(format, args...)})
}

// guard runs a function up to the first mistake, in a scope of its own.
func (c *checker) guard(def *syntax.Decl, f func()) (ok bool) {
	outer := c.scope
	c.scope = scope{def: def}
	defer func() {
		c.scope = outer
		switch r := recover().(type) {
		case nil:
		case *syntax.Error:
			c.errs = append(c.errs, r)
			ok = false
		default:
			panic(r)
		}
	}()
	f()
	return true
}

// decl returns the effect of what a declaration of a module defines.
func (c *checker) decl(d *syntax.Decl) *effect {
	if e := c.decls[d]; e != nil {
		return e
	}
	e := pure
	ok := c.guard(d, func() {
		switch d.Kind {
		case syntax.Var:
			e = &effect{sets: [kinds]set{read: {c.table.atom(atomKey{decl: d, kind: read})}}}
		case syntax.Const:
			if c.info.Decls[d].Value().Kind == syntax.OperType {
				// It can do what the usual built-in operators can.
				e = &effect{op: &operator{builtin: d.Name}}
			}
		case syntax.OpDef:
			if d.Qualifier == "nondet" {
				c.fail(d.Span, "QNT206", "nondet can only be used inside an action, not at the top level")
			}
			e = c.define(d)
		case syntax.Assume:
			c.expr(d.Expr)
		case syntax.Instance:
			for _, o := range d.Overrides {
				e := c.expr(o.Expr)
				if m := c.mode(e, "puredef"); m != "pureval" && m != "puredef" {
					c.fail(o.Expr.Span, "QNT201", "the constant %s must have a pure value, but this %s", o.Name, c.describe(e))
				}
			}
		}
	})
	if !ok {
		e = &effect{unknown: true}
	}
	c.decls[d] = e
	return e
}

// condition checks an initial action, a step or a property.
func (c *checker) condition(cond resolve.Condition) {
	c.guard(nil, func() {
		e := c.expr(cond.Expr)
		if len(e.sets[update]) > 0 && !cond.Action {
			c.fail(cond.Expr.Span, "QNT200", "a property can only read the state, but this %s", c.describe(e))
		}
	})
}

// define checks a definition, in a module or in an expression, and returns its effect.
func (c *checker) define(d *syntax.Decl) *effect {
	outer := c.scope
	c.scope = scope{needs: outer.needs, def: d}
	if d.Qualifier == "nondet" && !c.isPick(d.Expr) {
		c.fail(d.Expr.Span, "QNT204", "nondet %s must be the oneOf of a set", d.Name)
	}
	e := c.expr(d.Expr)
	qualifier := d.Qualifier
	if qualifier == "invariant" || qualifier == "observation" {
		qualifier = "val"
	}
	if mode := c.mode(e, qualifier); !fits(mode, qualifier) {
		if at := c.asTemporal; mode == "temporal" && at != nil {
			c.fail(at.Span, "QNT200", "%s makes a temporal formula of an action, which only a temporal definition can do, and not %s %s%s",
				syntax.Symbol(at.Name), resolve.Kind(d), d.Name, hints[at.Name])
		}
		if qualifier != d.Qualifier {
			c.fail(d.Span, "QNT200", "%s %s can only read the state, but it %s", resolve.Kind(d), d.Name, c.describe(e))
		}
		does := c.describe(e)
		if qualifier == "val" && mode == "def" {
			does = parameters(e)
		}
		c.fail(d.Span, "QNT200", "%s %s %s, so its qualifier must be %s", resolve.Kind(d), d.Name, does, resolve.Qualifier(mode))
	}
	outer.needs = c.needs
	c.scope = outer
	return e
}

var hints = map[string]string{
	"and":    ". Use all { ... } to combine actions",
	"or":     ". Use any { ... } for alternative actions",
	"exists": ". Use nondet x = S.oneOf() to pick a value in an action",
}

// isPick reports whether an expression is what a nondet can have.
func (c *checker) isPick(e *syntax.Expr) bool {
	return e.Kind == syntax.App && c.p.Refs[e] == nil && (e.Name == "oneOf" || e.Name == "apalache::generate")
}

// expr returns the effect of an expression.
func (c *checker) expr(e *syntax.Expr) *effect {
	switch e.Kind {
	case syntax.Name:
		return c.name(e)
	case syntax.Lambda:
		return c.lambda(e)
	case syntax.Let:
		c.decls[e.Def] = c.define(e.Def)
		if t := c.info.Exprs[e.Body].Value(); e.Def.Qualifier == "nondet" && t.Kind != syntax.BoolType {
			c.fail(e.Body.Span, "QNT205", "after nondet %s, there must be an action or a condition, but this has the type %s", e.Def.Name, t)
		}
		return c.expr(e.Body)
	case syntax.App:
		return c.app(e)
	}
	return pure
}

func (c *checker) name(e *syntax.Expr) *effect {
	ref := c.p.Refs[e]
	switch {
	case ref == nil:
		if c.info.Exprs[e].Value().Kind == syntax.OperType {
			return &effect{op: &operator{builtin: e.Name}}
		}
		return pure
	case ref.Param != nil:
		return c.parameter(ref.Param)
	case ref.Local():
		return c.decls[ref.Decl]
	}
	out := c.decl(ref.Decl)
	if insts := ref.Instances(); len(insts) > 0 {
		ch := &change{c: c, inst: insts, done: map[*atom]set{}, calls: map[*call]*effect{}}
		out = ch.effect(out)
	}
	return out
}

// parameter returns the effect of a parameter where nothing is known about it.
func (c *checker) parameter(p *syntax.Param) *effect {
	if c.info.Params[cmp.Or(c.table.origin[p], p)].Value().Kind == syntax.OperType {
		return &effect{op: &operator{param: p}}
	}
	return c.table.symbol(p, nil)
}

func (c *checker) lambda(e *syntax.Expr) *effect {
	outer := c.needs
	c.needs = nil
	result := c.expr(e.Body)
	if result.op != nil {
		c.fail(e.Body.Span, "QNT000", "the result of an operator cannot be an operator")
	}
	out := &effect{op: &operator{params: e.Params, result: result, needs: c.needs}}
	c.needs = outer
	return out
}

func (c *checker) app(e *syntax.Expr) *effect {
	if c.isPick(e) && (c.def == nil || c.def.Qualifier != "nondet") {
		c.fail(e.Span, "QNT203", "%s can only be used in the definition of a nondet", e.Name)
	}
	args := make([]*effect, len(e.Args))
	for i, a := range e.Args {
		args[i] = c.expr(a)
	}
	var out *effect
	if c.p.Refs[e] == nil {
		out = c.builtin(e.Name, args, places{e.Span, e.Args})
	} else {
		out = c.apply(c.name(e), args, e.Span)
	}
	if c.asTemporal == nil && !explicit[e.Name] && len(out.sets[update]) == 0 && slices.ContainsFunc(args, updates) {
		c.asTemporal = e
	}
	return out
}

// explicit has the operators that are there to make temporal formulas of actions.
var explicit = map[string]bool{
	"always": true, "eventually": true, "next": true, "orKeep": true, "mustChange": true, "enabled": true,
	"weakFair": true, "strongFair": true, "leadsTo": true,
}

// updates reports whether an argument is an action, or an operator that makes one.
func updates(e *effect) bool {
	if e.op != nil && e.op.result != nil {
		e = e.op.result
	}
	return len(e.sets[update].variables()) > 0
}

// apply finds the effect of a call of an operator.
func (c *checker) apply(f *effect, args []*effect, at syntax.Span) *effect {
	op := f.op
	switch {
	case op == nil:
		// There was a mistake, or the operator would be from a data structure, such as the variant Some. A spec cannot put
		// one there, so this call never happens, but a definition for it is no mistake.
		out := *f
		for _, a := range args {
			out.sets[read] = union(out.sets[read], a.sets[read])
			out.sets[temporal] = union(out.sets[temporal], a.sets[temporal])
		}
		return &out
	case op.builtin != "":
		return c.builtin(op.builtin, args, places{call: at})
	case op.param != nil:
		return c.table.symbol(op.param, c.table.call(op.param, args))
	}
	ch := &change{c: c, args: map[*syntax.Param]*effect{}, span: at, done: map[*atom]set{}, calls: map[*call]*effect{}}
	for i := range op.params {
		ch.args[&op.params[i]] = args[i]
	}
	out := ch.effect(op.result)
	needs := make([]*need, len(op.needs))
	for i, n := range op.needs {
		needs[i] = ch.need(n)
	}
	if ch.unknown || out.unknown {
		return &effect{unknown: true}
	}
	for _, n := range needs {
		c.need(n, at)
	}
	return out
}

// need checks a condition, or keeps it for the calls if it depends on symbols.
func (c *checker) need(n *need, at syntax.Span) {
	op := syntax.Symbol(n.op)
	if at != n.span {
		// at is the call that gives the wrong arguments.
		op = fmt.Sprintf("%s at %v", op, n.span.Pos)
	}
	open := false
	switch n.what {
	case none:
		s := n.sets[0]
		if v := s.variables(); len(v) > 0 {
			way := "is temporal and depends on"
			if n.kind == update {
				way = "updates"
			} else if n.kind == read {
				way = "reads"
			}
			c.fail(at, "QNT000", "this %s %v, which is not possible in an argument of %s", way, v, op)
		}
		open = s.open()
	case equal:
		for i, s := range n.sets {
			for _, o := range n.sets[i+1:] {
				if v, w := missing(s, o), missing(o, s); len(v) > 0 || len(w) > 0 {
					c.fail(at, "QNT000", "all actions in %s must update the same variables, but one updates %v, and another one %v", op, s, o)
				}
				open = open || (s.open() || o.open()) && !slices.Equal(s, o)
			}
		}
	case distinct:
		for i, s := range n.sets {
			for _, o := range n.sets[i+1:] {
				for _, a := range s.variables() {
					if o.has(a) {
						c.fail(at, "QNT202", "Multiple updates of variable %v in %s", set{a}, op)
					}
				}
				open = open || s.open() && len(o) > 0 || o.open() && len(s) > 0
			}
		}
	}
	if open {
		c.keep(n)
	}
}

// keep makes a condition a part of the operator that is checked now.
func (c *checker) keep(n *need) {
	if !slices.ContainsFunc(c.needs, func(o *need) bool { return sameNeed(n, o) }) {
		c.needs = append(c.needs, n)
	}
}

// missing returns the variables in one set that another one cannot have.
func missing(s, in set) set {
	if in.open() {
		return nil
	}
	return slices.DeleteFunc(s.variables(), in.has)
}
