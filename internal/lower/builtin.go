package lower

import (
	"slices"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
)

// over has the number of parameters of the operators that are an argument.
var over = map[string]int{
	"exists": 1, "forall": 1, "map": 1, "filter": 1, "select": 1, "mapBy": 1, "setBy": 1, "fold": 2, "foldl": 2, "foldr": 2,
}

// call is a call of a built-in operator.
type call struct {
	name string
	at   places
	// of are the arguments, and that of an operator is its result for the locals.
	of     []result
	locals [][]*core.Local
	live   bool
}

// builtin returns the result of a call of a built-in operator. from is the call in the source, if there is one.
func (b *builder) builtin(name string, args []arg, at syntax.Span, from *syntax.Expr) result {
	if name == "oneOf" || name == "apalache::generate" {
		b.fail(at, "QNT203", "%s can only be used in the definition of a nondet", name)
	}
	c := &call{name: name, at: places{at, args}}
	var bindings []*binding
	var effects []effect
	start, moved := b.epoch, false
	for i, a := range args {
		switch {
		case i == 1 && (name == "then" || name == "expect" || name == "reps"):
			b.next()
		case name == "actionAny", name == "ite" && i > 0, name == "matchVariant" && i > 0:
			// Only one of them happens, and it starts from the same state.
			moved = moved || b.epoch != start
			b.epoch = start
		}
		// The argument of enabled is an action by itself, also in a condition on a step.
		outer := b.context
		if name == "enabled" {
			b.relation = false
		}
		if name == "next" && b.relation {
			b.next()
			b.ahead = &ahead{epoch: b.epoch, values: map[*meaning]result{}}
		}
		var r result
		var locals []*core.Local
		if rule(name, i).operator {
			p := b.pass(a, at)
			if p.is.operator == nil {
				b.fail(c.at.arg(i), "QNT000", "an argument of %s must be an operator", syntax.Symbol(name))
			}
			// The locals around it are needed once, and not in each call.
			bindings = append(bindings, p.bindings...)
			given := make([]arg, max(over[name], 1))
			for j := range given {
				l := &core.Local{}
				locals = append(locals, l)
				given[j].is = &meaning{local: l, effect: element(name, effects, i, j)}
			}
			if j := soFar(name); j >= 0 {
				// From the second element on, it gets its own result.
				given[j].is.effect.addMode(false, p.result.effect)
			}
			r = b.apply(p.is.operator, given, c.at.arg(i), nil)
		} else {
			if a.is != nil && a.is.operator != nil || a.expr != nil && isOperator(b.info.Exprs[a.expr]) {
				b.fail(c.at.arg(i), "QNT000", "an operator cannot be an argument of %s here", syntax.Symbol(name))
			}
			if a.is != nil {
				r = b.use(a.is, at)
			} else {
				r = b.expr(a.expr, a.in)
			}
		}
		if name == "next" && b.relation {
			r = wrap(r, b.ahead.bindings)
			b.epoch, b.ahead = outer.epoch, outer.ahead
		}
		b.relation = outer.relation
		if name == "ite" && i == 0 || name == "matchVariant" && i == 0 {
			start = b.epoch
		}
		c.of, c.locals, c.live = append(c.of, r), append(c.locals, locals), c.live || r.live
		effects = append(effects, r.effect)
	}
	if moved || b.epoch != start && name != "actionAll" {
		b.next()
	}
	out := result{live: c.live, effect: b.flows(name, effects, c.at)}
	if out.effect.unknown {
		return broken
	}
	if !explicit[name] {
		b.noteTemporal(from, out.effect, effects)
	}
	b.translate(c, &out)
	return wrap(out, bindings)
}

// noteTemporal notes a call if it makes something temporal of an action.
func (b *builder) noteTemporal(from *syntax.Expr, out effect, args []effect) {
	if from != nil && len(b.calls) == 0 && b.asTemporal == nil && len(out.sets[update]) == 0 &&
		slices.ContainsFunc(args, func(e effect) bool { return len(e.sets[update].known()) > 0 }) {
		b.asTemporal = from
	}
}

// soFar returns which parameter of the operator of a fold has the result for the elements before, or -1 for something else.
func soFar(name string) int {
	switch name {
	case "fold", "foldl":
		return 0
	case "foldr":
		return 1
	}
	return -1
}

// element returns the effect of what a built-in operator gives to the operator that is its argument i, for the parameter j.
func element(name string, effects []effect, i, j int) (e effect) {
	switch at := soFar(name); {
	case name == "setBy" || name == "matchVariant" || name == "reps":
		return effects[0]
	case at == j:
		// This starts with the second argument.
		e = effects[1]
	case at >= 0:
		e = effects[0]
	default:
		e = effects[j]
	}
	// It is no action.
	e.sets[update], e.sets[choice] = nil, nil
	return e
}

// translate sets the value and the action of a call.
func (b *builder) translate(c *call, out *result) {
	at := c.at.call.Pos
	var values []core.Value
	var actions []core.Action
	hasValue, hasAction, isAction := true, true, false
	for _, r := range c.of {
		values, actions = append(values, r.value), append(actions, r.asAction())
		hasValue = hasValue && r.value != nil
		hasAction = hasAction && actions[len(actions)-1] != nil
		isAction = isAction || r.action != nil
	}
	switch c.name {
	case "and", "or", "implies":
		if hasValue {
			out.value = &core.Logic{Name: c.name, Args: values}
		} else {
			b.noValue(c)
		}
	case "actionAll":
		if hasValue {
			out.value = &core.Logic{Name: "and", Args: values}
		}
		if hasAction {
			for i, a := range actions {
				if g, ok := a.(*core.Guard); ok && g.Pos.File == nil {
					g.Pos = c.at.arg(i).Pos
				}
			}
			out.action = &core.All{Parts: actions}
		}
	case "actionAny":
		if hasValue {
			out.value = &core.Logic{Name: "or", Args: values}
		}
		if hasAction {
			out.action = &core.Any{Parts: actions, Pos: at}
		}
	case "ite":
		if values[0] == nil {
			b.noValue(c)
		}
		if hasValue {
			out.value = &core.If{Cond: values[0], Then: values[1], Else: values[2]}
		}
		if values[0] != nil && isAction && hasAction {
			out.action = &core.IfAction{Cond: values[0], Then: actions[1], Else: actions[2]}
		}
	case "matchVariant":
		m, a := &core.Match{Of: values[0], Pos: at}, &core.MatchAction{Of: values[0], Pos: at}
		all := values[0] != nil
		for i := 1; i < len(c.of); i += 2 {
			tag, l := c.at.args[i].expr.Name, c.locals[i+1][0]
			m.Cases = append(m.Cases, core.Case[core.Value]{Tag: tag, Local: l, Body: values[i+1]})
			a.Cases = append(a.Cases, core.Case[core.Action]{Tag: tag, Local: l, Body: actions[i+1]})
			all = all && actions[i+1] != nil
		}
		if hasValue {
			out.value = m
		}
		if isAction && all {
			out.action = a
		}
	case "enabled":
		if !b.program {
			out.value = never
		} else if a := actions[0]; a != nil {
			out.value = &core.Enabled{Action: a, Pos: at}
		}
	case "next":
		if !b.program {
			out.value = never
		} else if !b.relation {
			b.fail(c.at.call, "QNT200", "next is only possible inside orKeep or mustChange, as in always((next(x) >= x).orKeep(x)), and not in another next or in an action")
		} else if values[0] == nil {
			b.noValue(c)
		} else {
			out.value = &core.Next{In: values[0]}
		}
	case "always", "eventually", "leadsTo", "weakFair", "strongFair", "orKeep", "mustChange":
		if b.program {
			b.fail(c.at.call, "QNT200", "%s is a temporal formula, which has no value here", c.name)
		}
		out.value = never
	case "assign":
		to := c.of[0]
		if to.param != nil {
			// The calls say which variable it is.
			b.depends[to.param], b.assigns[to.param] = true, true
			out.action = &core.All{}
			break
		}
		if to.variable == nil && b.program {
			b.fail(c.at.arg(0), "QNT501", "the left side of an assignment must be a variable")
		}
		if values[1] != nil && (to.variable != nil || !b.program) {
			out.action = &core.Assign{Var: to.variable, Is: values[1], Pos: at}
			if b.relation && to.variable != nil {
				out.value = &core.Op{Name: "eq", Args: []core.Value{&core.Next{In: &core.Read{Var: to.variable, Pos: at}}, values[1]}, Pos: at}
			}
		}
	case "then":
		if hasAction {
			out.action = &core.Then{First: actions[0], Second: actions[1], Pos: last(actions[0], c.at.arg(0).Pos), SecondPos: c.at.arg(1).Pos}
		}
	case "expect":
		if actions[0] != nil && values[1] != nil {
			out.action = &core.Expect{First: actions[0], Cond: values[1], Pos: last(actions[0], c.at.arg(0).Pos), CondPos: c.at.arg(1).Pos}
		}
	case "reps":
		if values[0] != nil && actions[1] != nil {
			out.action = &core.Reps{Times: values[0], Local: c.locals[1][0], Body: actions[1], Pos: c.at.arg(1).Pos}
		}
	case "fail":
		if hasAction {
			out.action = &core.Fail{Action: actions[0], Pos: at}
		}
	case "field", "with":
		if values[0] == nil || c.name == "with" && values[2] == nil {
			break
		}
		if label := c.at.args[1].expr.Name; c.name == "field" {
			out.value = &core.Field{Of: values[0], Name: label}
		} else {
			out.value = &core.With{Of: values[0], Name: label, Is: values[2], Pos: at}
		}
	case "Rec":
		r := &core.Record{Pos: at}
		for i := 0; i < len(values); i += 2 {
			r.Names, r.Args = append(r.Names, c.at.args[i].expr.Name), append(r.Args, values[i+1])
		}
		if hasValue {
			out.value = r
		} else {
			b.noValue(c)
		}
	default:
		if !hasValue {
			b.noValue(c)
			break
		}
		if n := len(values) - 1; over[c.name] > 0 {
			out.value = &core.Over{Name: c.name, Args: values[:n], Func: core.Lambda{Params: c.locals[n], Body: values[n]}, Pos: at}
			break
		}
		out.value = &core.Op{Name: c.name, Args: values, Pos: at}
	}
}

// noValue reports an argument that has no value although the call needs one. The check of the effects accepts this, as Quint does.
func (b *builder) noValue(c *call) {
	if !b.program {
		return
	}
	hint := hints[c.name]
	if c.name == "ite" {
		// This one is about a nondet.
		hint = ""
	}
	for i, r := range c.of {
		if r.value == nil {
			b.fail(c.at.arg(i), "QNT200", "%s needs a value here, but this is an action%s", syntax.Symbol(c.name), hint)
		}
	}
}

// last returns the place of the action before a then or an expect, which is the last one of a chain.
func last(a core.Action, at syntax.Pos) syntax.Pos {
	if t, ok := a.(*core.Then); ok {
		return last(t.Second, t.SecondPos)
	}
	return at
}
