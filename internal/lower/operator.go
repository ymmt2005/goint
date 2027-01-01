package lower

import (
	"cmp"
	"slices"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// operator is something to call. It is one of a built-in operator, a constant without a value, a parameter of which nothing is known, a name, and a body with parameters.
type operator struct {
	builtin  string
	constant bool
	param    *syntax.Param
	// element is what an element of a value is that is an operator. No spec can put one there, so no call of it happens.
	element *meaning
	// unknown is true if there is a mistake in the definition.
	unknown bool

	// named is a name for an operator whose definition has other definitions around the operator. They have other values in each call.
	named *syntax.Expr
	// name is that of the definition, or empty for a lambda.
	name string
	// declared is true if the definition has the qualifier action.
	declared bool
	// passed is the argument if a parameter stands for it.
	passed *core.Argument

	params []syntax.Param
	body   *syntax.Expr
	// lets are around the lambda in a definition of a module. They have other values in each call.
	lets []*syntax.Expr
	// decl is the definition if it belongs to a module.
	decl *syntax.Decl
	// here is true for a lambda that is written where the operator is needed.
	here bool
	// temporal is true if the definition, or another name for it on the way here, has this qualifier.
	temporal bool

	// mode is what brings it into the Temporal mode as an argument, also if nothing calls it.
	mode set

	// in is the scope of the name or the body.
	in scope
	// bindings are the definitions around it.
	bindings []*binding
}

// arg is an argument, as an expression or as what it means.
type arg struct {
	expr *syntax.Expr
	in   scope
	is   *meaning
}

// operator returns the operator that an expression gives, or the one that it calls if it is an application. call is true if the operator is called right away.
func (b *builder) operator(e *syntax.Expr, in scope, call bool) *operator {
	o, temporal := b.follow(e, in, call)
	o.temporal = o.temporal || temporal
	return o
}

// follow is operator, and also reports whether one of the names is that of a temporal definition of a module.
func (b *builder) follow(e *syntax.Expr, in scope, call bool) (_ *operator, temporal bool) {
	var bindings []*binding
	here := true
	// alias is the first name on the way that is declared as an action. It counts more than what it stands for: pay and refund can both be other names of change.
	alias := ""
	named := func(o *operator) *operator {
		if alias != "" {
			o.name, o.declared = alias, true
		}
		return o
	}
	for {
		switch e.Kind {
		case syntax.Lambda:
			return named(&operator{params: e.Params, body: e.Body, in: in, bindings: bindings, here: here}), temporal
		case syntax.Let:
			m, more := b.define(e.Def, in)
			bindings = append(bindings, more...)
			e, in = e.Body, in.with(e.Def, m)
			continue
		case syntax.Name, syntax.App:
		default:
			b.fail(e.Span, "QNT000", "this is no operator")
		}
		here = false
		ref := b.p.Refs[e]
		if ref == nil {
			return &operator{builtin: e.Name, bindings: bindings}, temporal
		}
		if ref.Local() || ref.Param != nil {
			m := in.find(localOf(ref))
			if m.operator == nil {
				return &operator{element: m, bindings: bindings}, temporal
			}
			o := *m.operator
			o.here = false
			if ref.Param == nil {
				o.name, o.declared = ref.Decl.Name, ref.Decl.Qualifier == "action"
			} else {
				o.passed = m.passed
			}
			o.bindings = slices.Concat(bindings, o.bindings)
			return named(&o), temporal
		}
		at, d := b.p.Follow(in.at, ref), ref.Decl
		b.reach(at)
		next := scope{at: at}
		if d.Kind == syntax.Const {
			expr, from := at.Constant(d)
			if expr == nil {
				if b.program {
					b.constant(at, d, e.Span)
				}
				return &operator{constant: true, bindings: bindings}, temporal
			}
			d, next.at = &syntax.Decl{Expr: expr}, from
		} else if d.Kind == syntax.Var {
			b.fail(e.Span, "QNT000", "the variable %s cannot be an operator, since a state has only values", d.Name)
		} else if b.summary(d).unknown {
			return &operator{unknown: true}, temporal
		}
		temporal = temporal || d.Qualifier == "temporal"
		if lets, lambda := split(d.Expr); lambda != nil {
			o := &operator{lets: lets, params: lambda.Params, body: lambda.Body, in: next, bindings: bindings}
			if d.Kind == syntax.OpDef {
				o.decl, o.name, o.declared = d, b.nameOf(at, d), d.Qualifier == "action"
			}
			return named(o), temporal
		}
		if alias == "" && d.Qualifier == "action" {
			alias = at.Name(d.Name)
		}
		if !call && d.Expr.Kind == syntax.Let {
			return &operator{named: e, in: in, bindings: bindings}, temporal
		}
		e, in = d.Expr, next
	}
}

// split returns the lambda that a definition gives, and the definitions around it. There is none for another name of an operator.
func split(e *syntax.Expr) (lets []*syntax.Expr, lambda *syntax.Expr) {
	for ; e.Kind == syntax.Let; e = e.Body {
		lets = append(lets, e)
	}
	if e.Kind != syntax.Lambda {
		return nil, nil
	}
	return lets, e
}

// inside translates a body with definitions around it.
func (b *builder) inside(lets []*syntax.Expr, body *syntax.Expr, in scope) result {
	var bindings []*binding
	for _, l := range lets {
		m, more := b.define(l.Def, in)
		in, bindings = in.with(l.Def, m), append(bindings, more...)
	}
	return wrap(b.expr(body, in), bindings)
}

// unknown returns the meaning of a parameter of which only the type is known.
func (b *builder) unknown(p *syntax.Param, t *types.Type) *meaning {
	if isOperator(t) {
		return &meaning{operator: &operator{param: p}}
	}
	m := &meaning{local: &core.Local{Name: p.Name}, param: p, effect: anything(p)}
	switch t.Value().Kind {
	case syntax.BoolType, syntax.TypeVar, syntax.SumType, syntax.TypeName:
	default:
		// It cannot be an action.
		m.effect.sets[update], m.effect.sets[choice] = nil, nil
	}
	return m
}

// alone checks an operator by itself, with parameters of which nothing is known.
func (b *builder) alone(o *operator, t *types.Type) signature {
	out := signature{operator: true}
	epoch := b.epoch
	defer func() { b.epoch = epoch }()
	switch {
	case o.unknown:
		out.unknown = true
	case o.decl != nil:
		s := b.summary(o.decl)
		out.params = s.params
		out.effect = s.effect.change(func(a atom) set { return b.moved(a, o.in.at) })
	case o.body != nil:
		in := o.in
		for i := range o.params {
			p := &o.params[i]
			out.params = append(out.params, p)
			in = in.with(p, b.unknown(p, b.info.Params[p]))
		}
		out.effect = b.inside(o.lets, o.body, in).effect
	default:
		var args []arg
		for _, t := range t.Value().Args[:len(t.Value().Args)-1] {
			p := &syntax.Param{Name: "_"}
			out.params = append(out.params, p)
			args = append(args, arg{is: b.unknown(p, t)})
		}
		out.effect = b.apply(o, args, syntax.Span{}, nil).effect
	}
	out.addMode(o.temporal)
	return out
}

// passed is an argument of a definition.
type passed struct {
	is *meaning
	// result is the argument at the call. That of an operator says only whether it is in the Temporal mode.
	result   result
	bindings []*binding
}

// givesOperator reports whether an expression of a type is an operator in this scope. The type does not always say so: in def g(f) = h(f), f can be anything, and
// a call can give g an operator.
func (b *builder) givesOperator(e *syntax.Expr, t *types.Type, in scope) bool {
	if isOperator(t) {
		return true
	}
	var inner []*syntax.Decl
	for {
		switch e.Kind {
		case syntax.Let:
			inner = append(inner, e.Def)
			e = e.Body
			continue
		case syntax.Name:
		default:
			return false
		}
		switch ref := b.p.Refs[e]; {
		case ref == nil:
			return false
		case ref.Param != nil:
			return in.find(ref.Param).operator != nil
		case !ref.Local():
			return false
		case slices.Contains(inner, ref.Decl):
			e = ref.Decl.Expr
		default:
			return in.find(ref.Decl).operator != nil
		}
	}
}

// pass returns what a parameter stands for in a call. at is the call.
func (b *builder) pass(a arg, at syntax.Span) passed {
	if a.is != nil {
		return b.passOn(a.is, at)
	}
	e, in := a.expr, a.in
	if t := b.info.Exprs[e]; b.givesOperator(e, t, in) {
		o := b.operator(e, in, false)
		// A type that is only a variable does not say how to call it. Then this is another name for an operator that has its mode already.
		if isOperator(t) {
			s, ok := b.modes[e]
			if !ok {
				s = b.alone(o, t).sets[mode]
				b.modes[e] = s
			}
			// b.modes is for all calls, so it has the parameters of the definitions around it. Here, the scope knows what they are.
			o.mode = in.filled(s)
		}
		bindings := o.bindings
		o.bindings = nil
		p := b.passOn(&meaning{operator: o}, at)
		p.bindings = bindings
		return p
	}
	if e.Kind == syntax.Name {
		if ref := b.p.Refs[e]; ref != nil && ref.Param != nil {
			return b.passOn(in.find(ref.Param), e.Span)
		}
	}
	if b.byName || b.noValueYet(e, in) {
		return passed{is: &meaning{expr: &byName{expr: e, in: in, untranslated: true}}}
	}
	epoch := b.epoch
	r := b.expr(e, in)
	moves := b.epoch != epoch
	b.epoch = epoch
	m := &meaning{effect: r.effect, epoch: epoch}
	if b.relation {
		m.source = &byName{expr: e, in: in}
	}
	switch {
	case r.variable != nil:
		m.variable, m.later = r.variable, &binding{is: r.value, when: core.Kept}
		return passed{m, r, []*binding{m.later}}
	case r.isValue():
		m.local = &core.Local{}
		m.argument = &binding{local: m.local, is: r.value, when: core.Now}
		return passed{m, r, []*binding{m.argument}}
	}
	m.expr = &byName{expr: e, in: in, first: &r, relation: b.relation, moves: moves}
	return passed{m, r, nil}
}

// passOn is pass for a name that already is a parameter.
func (b *builder) passOn(m *meaning, at syntax.Span) passed {
	switch {
	case m.operator != nil:
		var is effect
		is.sets[mode] = m.operator.mode
		return passed{is: m, result: result{effect: is}}
	case m.expr != nil && m.expr.untranslated && !b.byName:
		// A condition evaluates the arguments of its calls first, like anywhere else.
		return b.pass(arg{expr: m.expr.expr, in: m.expr.in}, at)
	case m.expr != nil:
		return passed{is: m, result: b.again(m)}
	}
	return passed{is: m, result: b.use(m, at)}
}

// again returns the translation of a name that goes on to another call. It counts as no use.
func (b *builder) again(m *meaning) result {
	x := m.expr
	switch {
	case x.first == nil:
		return result{}
	case x.relation == b.relation:
		return *x.first
	}
	epoch := b.epoch
	r := b.expr(x.expr, x.in)
	b.epoch = epoch
	if m.epoch == epoch {
		// The next one that asks can have it, too. Without this, each call in a chain of calls would double the work.
		x.first, x.relation, x.used = &r, b.relation, false
	}
	return r
}

// apply returns the result of a call. from is the call in the source, if there is one.
func (b *builder) apply(o *operator, args []arg, at syntax.Span, from *syntax.Expr) result {
	r := b.applyTo(o, args, at, from)
	r.effect.addMode(o.temporal)
	return r
}

func (b *builder) applyTo(o *operator, args []arg, at syntax.Span, from *syntax.Expr) result {
	switch {
	case o.named != nil:
		o := b.operator(o.named, o.in, true)
		return wrap(b.apply(o, args, at, from), o.bindings)
	case o.builtin != "":
		return b.builtin(o.builtin, args, at, from)
	}
	ps := make([]passed, len(args))
	var effects []effect
	for i, a := range args {
		ps[i] = b.pass(a, at)
		effects = append(effects, ps[i].result.effect)
	}
	if o.constant {
		// It can do what the usual built-in operators can.
		live := slices.ContainsFunc(ps, func(p passed) bool { return p.result.live })
		return result{value: never, effect: b.flows("constant", effects, places{at, args}), live: live}
	}
	r := b.enter(o, ps, effects, at, from)
	r.effect.addMode(false, effects...)
	return r
}

// enter returns the result of a call of something that is no built-in operator, with the effects of its arguments.
func (b *builder) enter(o *operator, ps []passed, effects []effect, at syntax.Span, from *syntax.Expr) result {
	switch {
	case o.unknown:
		return broken
	case o.element != nil:
		out := result{value: never, effect: o.element.effect}
		for _, p := range ps {
			for _, k := range []kind{read, temporal} {
				out.effect.sets[k] = union(out.effect.sets[k], p.result.effect.sets[k])
			}
		}
		return out
	case o.param != nil:
		b.depends[o.param] = true
		return result{value: never, effect: anything(o.param)}
	case o.decl != nil:
		if r, ok := b.share(o.in.at, o.decl, ps, at); ok {
			b.noteTemporal(from, r.effect, effects)
			if do, ok := r.action.(*core.Do); ok && o.declared {
				do.Name = o.name
			}
			return usedArgument(r, o.passed)
		}
	}
	in, live := o.in, false
	var bindings []*binding
	for i, p := range ps {
		in, live, bindings = in.with(&o.params[i], p.is), live || p.result.live, append(bindings, p.bindings...)
	}
	var gets []*core.Argument
	for i, p := range ps {
		if p.is.operator == nil && !p.result.acts() {
			continue
		}
		if p.is.passed == nil {
			if o := p.is.operator; o != nil {
				p.is.passed = o.passed
			}
			p.is.passed = cmp.Or(p.is.passed, &core.Argument{Name: o.params[i].Name})
		}
		gets = append(gets, p.is.passed)
	}
	calls := b.calls
	if !o.here {
		b.calls = append(calls, at)
	}
	r := b.inside(o.lets, o.body, in)
	b.calls = calls
	b.noteTemporal(from, r.effect, effects)
	if name := o.name; name != "" || from != nil {
		if name == "" {
			// It is a lambda, and the call has the name of a parameter.
			name = from.Name
		}
		r = named(r, core.Written{Name: name, Args: written(o.params, ps, r.effect), Pos: at.Pos, Declared: o.declared, Gets: gets})
		r = usedArgument(r, o.passed)
	}
	r.live = r.live || live
	return wrap(r, bindings)
}

// written returns the arguments of a call that are values. A variable that the call assigns to is not among them.
func written(params []syntax.Param, ps []passed, does effect) (args []core.Arg) {
	for i, p := range ps {
		switch m := p.is; {
		case m.variable != nil && slices.Contains(does.sets[update], atom{v: m.variable}):
		case m.variable != nil:
			args = append(args, core.Arg{Name: params[i].Name, Is: &core.Read{Var: m.variable}})
		case m.local != nil:
			args = append(args, core.Arg{Name: params[i].Name, Is: &core.Get{Local: m.local}})
		}
	}
	return args
}

// usedArgument marks the use of a parameter that stands for an action. a is nil if it is none.
func usedArgument(r result, a *core.Argument) result {
	if a != nil && r.acts() {
		r.action = &core.UsedArgument{Of: a, In: r.action}
	}
	return r
}

func named(r result, w core.Written) result {
	if r.value != nil {
		r.value = &core.Named{Written: w, In: r.value}
	}
	if r.action != nil {
		r.action = &core.NamedAction{Written: w, In: r.action}
	}
	return r
}

// call calls a definition of a module that is no operator.
func (b *builder) call(at resolve.Place, d *syntax.Decl, ps []passed, span syntax.Span) result {
	r, ok := b.share(at, d, ps, span)
	if !ok {
		// It has a temporal operator, and stands for its expression.
		r = named(b.expr(d.Expr, scope{at: at}), core.Written{Name: d.Name, Pos: span.Pos, Declared: d.Qualifier == "action"})
	}
	r.effect.addMode(d.Qualifier == "temporal")
	return r
}

// share calls a definition without writing it out, if this is possible.
func (b *builder) share(at resolve.Place, d *syntax.Decl, ps []passed, span syntax.Span) (result, bool) {
	s := b.summary(d)
	if s.unknown {
		return broken, true
	}
	if b.program && (b.isFormal(d.Expr, scope{}) || len(ps) > 0 && b.has(next, d.Expr, scope{})) {
		// Inside next, a parameter needs the expression that the call has for it.
		return result{}, false
	}
	values := true
	for _, p := range ps {
		if p.is.operator != nil {
			return result{}, false
		}
		values = values && p.result.isValue()
	}
	if b.program && (!values || s.assigns) || !b.program && s.depends {
		return result{}, false
	}
	for _, a := range s.without {
		does := ps[slices.Index(s.params, a.param)].result.effect.sets[a.of]
		if len(does.known()) > 0 {
			return result{}, false
		}
		for _, a := range does {
			b.without[a] = true
		}
	}
	out := result{live: s.live}
	out.effect = s.effect.change(func(a atom) set {
		if i := slices.Index(s.params, a.param); a.v == nil && i >= 0 {
			return ps[i].result.effect.sets[a.of]
		}
		return b.moved(a, at)
	})
	if s.moves {
		b.next()
	}
	for _, p := range ps {
		out.live = out.live || p.result.live
		out.effect.unknown = out.effect.unknown || p.result.effect.unknown
	}
	if !b.program {
		if s.value {
			out.value = never
		}
		if s.action {
			out.action = &core.All{}
		}
		return out, true
	}
	relation := b.relation && isAction(d)
	f := b.function(key{at.Copy(), d, relation}, b.nameOf(at, d), d.Pos, func(f *core.Func) {
		b.temporal, b.relation, b.shared = d.Qualifier == "temporal", relation, len(ps) > 0
		e, in := d.Expr, scope{at: at}
		lets, lambda := split(e)
		if lambda != nil {
			e = lambda.Body
			for i := range lambda.Params {
				p := &lambda.Params[i]
				l := &core.Local{Name: p.Name}
				f.Params = append(f.Params, l)
				in = in.with(p, &meaning{local: l, shared: true, epoch: b.epoch})
			}
		}
		r := b.inside(lets, e, in)
		f.Value = r.value
		if !b.relation && (isAction(d) || r.value == nil) {
			f.Action = r.asAction(e.Pos)
		}
	})
	args := make([]core.Value, len(ps))
	for i, p := range ps {
		args[i] = p.result.value
	}
	if f.Value != nil {
		out.value = &core.Call{Func: f, Args: args, Pos: span.Pos}
	}
	if f.Action != nil {
		do := &core.Do{Func: f, Args: args, Pos: span.Pos}
		if d.Qualifier == "action" {
			do.Name = f.Name
		}
		out.action = do
	}
	return out, true
}

// moved returns an atom of the check of a module as it is in the program.
func (b *builder) moved(a atom, at resolve.Place) set {
	h, ok := b.home[a.v]
	if !ok {
		// This is no variable of a module.
		return set{a}
	}
	return set{{v: b.variable(b.p.Move(h.at, at), h.decl)}}
}

// summary is what the check of a definition of a module finds.
type summary struct {
	signature
	// value and action say what it can be.
	value, action bool
	live          bool
	// moves is true if it goes on to another state of a run.
	moves bool
	// depends and assigns are those of context, for its parameters.
	depends, assigns bool
	without          []atom
}

// summary checks a definition by itself.
func (b *builder) summary(d *syntax.Decl) *summary {
	if s := b.summaries[d]; s != nil {
		return s
	}
	program := b.program
	b.program = false
	defer func() { b.program = program }()
	s := &summary{}
	in := scope{at: b.roots[b.modules[d]]}
	ok := b.guard(func() {
		b.temporal = d.Qualifier == "temporal"
		switch d.Kind {
		case syntax.OpDef:
			b.definition(d, s, in)
		case syntax.Assume:
			b.condition(d.Expr, in)
		case syntax.Instance:
			for _, o := range d.Overrides {
				b.override(o, in)
			}
		}
		s.moves = b.epoch != 0
		for _, p := range s.params {
			s.depends, s.assigns = s.depends || b.depends[p], s.assigns || b.assigns[p]
		}
		for a := range b.without {
			if slices.Contains(s.params, a.param) {
				s.without = append(s.without, a)
			}
		}
	})
	s.unknown = s.unknown || !ok
	b.summaries[d] = s
	return s
}

func (b *builder) definition(d *syntax.Decl, s *summary, in scope) {
	if d.Qualifier == "nondet" {
		b.fail(d.Span, "QNT206", "nondet can only be used inside an action, not at the top level")
	}
	if lets, lambda := split(d.Expr); lambda != nil {
		s.operator = true
		for i := range lambda.Params {
			p := &lambda.Params[i]
			s.params = append(s.params, p)
			in = in.with(p, b.unknown(p, b.info.Params[p]))
		}
		r := b.inside(lets, lambda.Body, in)
		s.effect, s.live, s.value, s.action = r.effect, r.live, r.value != nil, r.action != nil && isAction(d) || r.value == nil && r.action != nil
		b.check(d, s.signature)
		return
	}
	if isOperator(b.info.Decls[d]) {
		s.signature = b.alone(b.operator(d.Expr, in, true), b.info.Decls[d])
		b.check(d, s.signature)
		return
	}
	r := b.expr(d.Expr, in)
	s.effect, s.live, s.value, s.action = r.effect, r.live, r.value != nil, r.action != nil && isAction(d) || r.value == nil && r.action != nil
	b.checkResult(d, r)
}

// condition checks an expression that must not do anything. Only a property can be temporal.
func (b *builder) condition(e *syntax.Expr, in scope) result {
	r := b.expr(e, in)
	if !b.temporal {
		b.noMode(r.effect, e.Span, "this must be a condition on a state", "")
	}
	if len(r.effect.sets[choice].known()) > 0 {
		b.fail(e.Span, "QNT200", "this value depends on a nondet, which only an action can do")
	}
	return r
}

func (b *builder) override(o syntax.Override, in scope) {
	s := signature{}
	if t := b.info.Exprs[o.Expr]; isOperator(t) {
		s = b.alone(b.operator(o.Expr, in, true), t)
	} else {
		s.effect = b.condition(o.Expr, in).effect
	}
	if m := s.least("puredef"); !s.unknown && m != "pureval" && m != "puredef" {
		b.fail(o.Expr.Span, "QNT201", "the constant %s must have a pure value, but this %s", o.Name, s)
	}
}
