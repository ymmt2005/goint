package lower

import (
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// This file translates temporal properties. All definitions with a temporal operator are written out, and so are their arguments and the definitions inside them: a name in a temporal formula stands for its
// expression, which has another value at another place. The parts without a temporal operator become functions, and are translated like any other value or action. In a condition on a step, an action is a
// condition on two states. A name there has a value, as usual, but it also remembers its expression, since next(k) needs the value of k in the next state.

// These are the kinds of built-in operators that has looks for.
const (
	// formal are those that have no value in a state or for a step. enabled and next have one.
	formal operators = iota
	next
)

type operators int

func (o operators) has(name string) bool {
	if o == next {
		return name == "next"
	}
	return name != "enabled" && name != "next" && explicit[name]
}

// search is a question to has.
type search struct {
	use
	of operators
}

// isFormal reports whether an expression has a temporal operator. If this says no for a formula, the translation finds that it has no value, so no answer depends on it.
func (b *builder) isFormal(e *syntax.Expr, in scope) bool { return b.has(formal, e, in) }

// has reports whether an expression has one of some operators, also in the definitions that it uses. A definition in it that nothing uses does not count.
func (b *builder) has(of operators, e *syntax.Expr, in scope) bool {
	k := search{use{e, in.locals}, of}
	is, ok := b.found[k]
	if !ok {
		is = b.find(of, e, in)
		b.found[k] = is
	}
	return is
}

func (b *builder) find(of operators, e *syntax.Expr, in scope) bool {
	switch e.Kind {
	case syntax.Lambda, syntax.Let:
		// The definition counts where the body uses it.
		return b.has(of, e.Body, in)
	case syntax.Name, syntax.App:
	default:
		return false
	}
	if slices.ContainsFunc(e.Args, func(a *syntax.Expr) bool { return b.has(of, a, in) }) {
		return true
	}
	ref := b.p.Refs[e]
	switch {
	case ref == nil:
		return of.has(e.Name)
	case ref.Param == nil && !ref.Local():
		return ref.Decl.Kind == syntax.OpDef && b.has(of, ref.Decl.Expr, scope{})
	}
	for l := in.locals; l != nil; l = l.up {
		if l.name != localOf(ref) {
			continue
		}
		switch m := l.is; {
		case m.expr != nil:
			return b.has(of, m.expr.expr, m.expr.in)
		case m.operator == nil:
			return false
		case m.operator.builtin != "":
			return of.has(m.operator.builtin)
		case m.operator.named != nil:
			return b.has(of, m.operator.named, m.operator.in)
		case m.operator.body != nil:
			return b.has(of, m.operator.body, m.operator.in)
		}
		return false
	}
	// It is not in the scope if it is inside the expression.
	return ref.Param == nil && b.has(of, ref.Decl.Expr, in)
}

// localOf returns what an expression refers to in a scope.
func localOf(ref *resolve.Ref) any {
	if ref.Param != nil {
		return ref.Param
	}
	return ref.Decl
}

// noValueYet reports whether an expression in a property has no value where it is: a temporal formula never has one, and a next only in a condition on a step. This must not matter if nothing uses the expression.
func (b *builder) noValueYet(e *syntax.Expr, in scope) bool {
	return b.program && b.parts != nil && (b.isFormal(e, in) || (!b.relation || b.shared) && b.has(next, e, in))
}

// property translates a condition that is a temporal property.
func (b *builder) property(i int, c resolve.Condition, main resolve.Place) *core.Func {
	f := &core.Func{Name: fmt.Sprintf("condition %d", i), Pos: c.Expr.Pos}
	in := scope{at: main}
	// This finds what is wrong with the effects.
	b.program = false
	r := func() result {
		defer func() { b.program = true }()
		b.temporal = true
		return b.condition(c.Expr, in)
	}()
	if b.wrong || r.effect.unknown {
		return f
	}
	if s := r.effect.sets[update]; len(s) > 0 {
		b.fail(c.Expr.Span, "QNT200", "a property can only read the state, but this updates %v", s)
	}
	b.context = newContext()
	b.byName = true
	b.rigid, b.parts = nil, map[part]*core.Func{}
	defer func() { b.parts = nil }()
	f.Formula = b.formula(c.Expr, in, "")
	// A temporal operator in a definition or an argument that nothing uses does not count.
	temporal := false
	core.Walk(f.Formula, func(f core.Formula) {
		switch f.(type) {
		case *core.Always, *core.Eventually, *core.Fair:
			temporal = true
		}
	})
	if !temporal {
		b.fail(c.Expr.Span, "QNT200", "this property has no temporal operator such as always, so it would only say something about the first state")
	}
	return f
}

// formula translates an expression in a temporal property. under is always or eventually if the expression is directly below this operator.
func (b *builder) formula(e *syntax.Expr, in scope, under string) core.Formula {
	b.grow(e)
	if ref := b.p.Refs[e]; e.Kind == syntax.Name && ref != nil && (ref.Param != nil || ref.Local()) {
		if m := in.find(localOf(ref)); m.expr != nil {
			return b.formula(m.expr.expr, m.expr.in, under)
		}
	}
	if !b.isFormal(e, in) {
		return b.holds(arg{expr: e, in: in}, func() result { return b.expr(e, in) })
	}
	switch e.Kind {
	case syntax.Let:
		m, _ := b.define(e.Def, in)
		return b.formula(e.Body, in.with(e.Def, m), under)
	case syntax.Name:
		place, d := b.p.Follow(in.at, b.p.Refs[e]), b.p.Refs[e].Decl
		b.reach(place)
		b.nameOf(place, d)
		return b.formula(d.Expr, scope{at: place}, under)
	}
	args := make([]arg, len(e.Args))
	for i, a := range e.Args {
		args[i] = arg{expr: a, in: in}
	}
	return b.applied(b.operator(e, in, true), args, e.Span, under)
}

// applied translates a call.
func (b *builder) applied(o *operator, args []arg, at syntax.Span, under string) core.Formula {
	switch {
	case o.named != nil:
		return b.applied(b.operator(o.named, o.in, true), args, at, under)
	case o.builtin != "":
		return b.temporalOperator(o.builtin, places{at, args}, under)
	case o.body == nil:
		b.fail(at, "QNT501", "goint cannot call this in a temporal property")
	}
	in := o.in
	for i := range o.params {
		in = in.with(&o.params[i], b.pass(args[i], at).is)
	}
	for _, l := range o.lets {
		m, _ := b.define(l.Def, in)
		in = in.with(l.Def, m)
	}
	calls := b.calls
	if !o.here {
		b.calls = append(slices.Clip(calls), at)
	}
	defer func() { b.calls = calls }()
	return b.formula(o.body, in, under)
}

// temporalOperator translates a call of a built-in operator with a temporal formula in it.
func (b *builder) temporalOperator(name string, c places, under string) core.Formula {
	part := func(i int, under string) core.Formula {
		if m := c.args[i].is; m != nil {
			// This is an element of a set, which can be a Boolean.
			return b.holds(c.args[i], func() result { return b.use(m, c.call) })
		}
		return b.formula(c.args[i].expr, c.args[i].in, under)
	}
	not := func(f core.Formula) core.Formula { return &core.Not{Of: f} }
	and := func(parts ...core.Formula) core.Formula { return &core.Join{Parts: parts} }
	or := func(parts ...core.Formula) core.Formula { return &core.Join{Or: true, Parts: parts} }
	switch name {
	case "and", "or", "actionAll", "actionAny":
		out := &core.Join{Or: name == "or" || name == "actionAny"}
		for i := range c.args {
			out.Parts = append(out.Parts, part(i, ""))
		}
		return out
	case "not":
		return not(part(0, ""))
	case "implies":
		return or(not(part(0, "")), part(1, ""))
	case "iff":
		p, q := part(0, ""), part(1, "")
		return or(and(p, q), and(not(p), not(q)))
	case "ite":
		cond := part(0, "")
		return or(and(cond, part(1, "")), and(not(cond), part(2, "")))
	case "always":
		return &core.Always{Of: part(0, name)}
	case "eventually":
		return &core.Eventually{Of: part(0, name)}
	case "leadsTo":
		return &core.Always{Of: or(not(part(0, "")), &core.Eventually{Of: part(1, "")})}
	case "exists", "forall":
		return b.each(name, c)
	case "weakFair", "strongFair":
		return b.fair(name, c)
	case "orKeep", "mustChange":
		need := map[string]string{"orKeep": "always", "mustChange": "eventually"}[name]
		if under != need {
			b.fail(c.call, "QNT200", "%s is only possible directly below %s, as in %s(A.%s(vars)). A condition around it can go into A", name, need, need, name)
		}
		a := c.args[0]
		return &core.Step{Vars: b.watched(name, c.args[1], c.arg(1)), Keep: name == "orKeep", Cond: b.part(a, func() result {
			b.relation = true
			r := b.expr(a.expr, a.in)
			r.action = nil
			return r
		})}
	}
	b.fail(c.call, "QNT200", "an argument of %s cannot be a temporal formula", syntax.Symbol(name))
	return nil
}

// each translates a quantifier.
func (b *builder) each(name string, c places) core.Formula {
	set, body := c.args[0], b.pass(c.args[1], c.call)
	if b.isFormal(set.expr, set.in) {
		b.fail(c.arg(0), "QNT200", "the set of %s cannot be a temporal formula", name)
	}
	out := &core.Each{Some: name == "exists"}
	out.Of = b.part(set, func() result {
		r := b.expr(set.expr, set.in)
		if s := r.effect.sets[read]; len(s) > 0 {
			b.fail(c.arg(0), "QNT200", "the set of %s with a temporal formula must be the same in all states, but this reads %v", name, s)
		}
		return r
	})
	m := &meaning{local: &core.Local{}}
	b.rigid = append(b.rigid, m)
	out.In = b.applied(body.is.operator, []arg{{is: m}}, c.arg(1), "")
	b.rigid = b.rigid[:len(b.rigid)-1]
	return out
}

// fair translates weakFair and strongFair.
func (b *builder) fair(name string, c places) core.Formula {
	out := &core.Fair{Strong: name == "strongFair", Vars: b.watched(name, c.args[1], c.arg(1))}
	a := c.args[0]
	if b.isFormal(a.expr, a.in) {
		b.fail(c.arg(0), "QNT200", "%s needs an action, but this is a temporal formula", name)
	}
	out.Action = b.part(a, func() result {
		r := b.expr(a.expr, a.in)
		for _, v := range out.Vars {
			if !slices.Contains(r.effect.sets[update], atom{v: v}) {
				b.fail(c.arg(0), "QNT200", "this action must say what the next value of %s is, since %s asks whether it can change", v.Short, name)
			}
		}
		// In the place of a value, only the action counts.
		return result{action: r.asAction(a.expr.Pos), effect: r.effect}
	})
	return out
}

// holds translates a condition on the state.
func (b *builder) holds(a arg, translate func() result) core.Formula {
	return &core.Holds{Cond: b.part(a, func() result {
		r := translate()
		r.action = nil
		return r
	})}
}

// part makes a function of a part of a property that has a value or an action by itself. If the property has it several times, there is one function. It is always of the same kind, since only a
// condition on a state can be there through a name.
func (b *builder) part(a arg, translate func() result) *core.Func {
	f := &core.Func{Name: "property"}
	if a.expr != nil {
		k := part{use: use{a.expr, a.in.locals}, at: a.in.at}
		if n := len(b.rigid); n > 0 {
			k.rigid = b.rigid[n-1]
		}
		if f := b.parts[k]; f != nil {
			return f
		}
		b.parts[k] = f
		f.Pos = a.expr.Pos
	}
	outer := b.context
	b.context = newContext()
	b.calls, b.temporal = outer.calls, true
	// Each function has locals of its own.
	var locals []*core.Local
	for _, m := range b.rigid {
		locals = append(locals, m.local)
		m.local = &core.Local{Name: m.local.Name}
		f.Params = append(f.Params, m.local)
	}
	r := translate()
	for i, m := range b.rigid {
		m.local = locals[i]
	}
	if f.Value, f.Action = r.value, r.action; f.Value == nil && f.Action == nil {
		b.fail(a.expr.Span, "QNT200", "this is an action, which has no value here")
	}
	b.context = outer
	return f
}

// watched returns the variables that must change, or must not.
func (b *builder) watched(name string, a arg, at syntax.Span) []*core.Var {
	var out []*core.Var
	refuse := func(why string) {
		b.fail(at, "QNT200", "the last argument of %s must be a variable or a tuple of variables%s", name, why)
	}
	var visit func(e *syntax.Expr, in scope)
	visit = func(e *syntax.Expr, in scope) {
		ref := b.p.Refs[e]
		switch {
		case e.Kind == syntax.App && ref == nil && (e.Name == "Tup" || e.Name == "Set" && len(e.Args) == 1) && len(e.Args) > 0:
			for _, a := range e.Args {
				visit(a, in)
			}
		case e.Kind == syntax.App && ref == nil && e.Name == "Set":
			refuse(". A set does not change if two variables exchange their values, so this would miss a step")
		case e.Kind != syntax.Name || ref == nil:
			refuse("")
		case ref.Param != nil || ref.Local():
			m := in.find(localOf(ref))
			if m.expr == nil {
				refuse("")
			}
			visit(m.expr.expr, m.expr.in)
		default:
			place, d := b.p.Follow(in.at, ref), ref.Decl
			b.reach(place)
			switch d.Kind {
			case syntax.Var:
				if v := b.variable(place, d); !slices.Contains(out, v) {
					out = append(out, v)
				}
			case syntax.OpDef:
				visit(d.Expr, scope{at: place})
			default:
				refuse("")
			}
		}
	}
	visit(a.expr, a.in)
	return out
}
