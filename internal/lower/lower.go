// Package lower checks what a spec does with the state, and translates it into package core.
//
// It refuses branches of an action that update different variables, two updates of a variable in one step, a definition that does more than its qualifier says, and a value that
// depends on a nondet. The verdicts are those of Quint, except for those in docs/differences.md.
//
// Quint compares sets of variables by unification. Here, a call with an operator or an action as its argument is written out, with the argument in its place. Then every set of
// variables is known, so all checks are comparisons. A definition is also checked by itself, with parameters of which nothing is known. That finds the mistakes that do
// not depend on them, and whether the qualifier is right.
package lower

import (
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
	"github.com/ymmt2005/goint/internal/value"
)

var booleans = value.NewSet(value.Bool(false), value.Bool(true))

// maxSize limits how large a definition can become when its calls are written out. The number is that of expressions. Only tests change it.
var maxSize = 5_000_000

// Check checks all modules, but no conditions: Program does that. If the error is of the type syntax.Errors, the spec has mistakes.
func Check(p *resolve.Program, info *types.Info) error {
	return newBuilder(p, info).checkAll()
}

type builder struct {
	// wrong is true if a module has a mistake.
	wrong bool
	p     *resolve.Program
	info  *types.Info
	// program is true for the translation, and false for the check of a module by itself. In the latter, constants have no values.
	program bool
	// roots are the places for the checks.
	roots     map[*resolve.Module]resolve.Place
	modules   map[*syntax.Decl]*resolve.Module
	summaries map[*syntax.Decl]*summary
	// checked has the definitions inside expressions that are checked, and modes what brings the operators that are arguments into the Temporal mode.
	checked map[*syntax.Decl]bool
	modes   map[*syntax.Expr]set
	errs    syntax.Errors

	vars  map[key]*core.Var
	home  map[*core.Var]home
	order []*core.Var
	names map[string]bool
	funcs map[key]*function
	// defined are the definitions that the program needs, with their names.
	defined map[key]bool
	named   []string
	// assumed has the places whose assumptions are in the program.
	assumed     map[resolve.Place]bool
	assumptions []*core.Func
	// lacks has the constants without a value that the current definition needs.
	lacks syntax.Errors

	size int
	// formal has the expressions for which it is known whether they have a temporal operator.
	formal map[use]bool
	// rigid are the locals of the quantifiers around a part of a temporal property, and parts has the functions so far.
	rigid []*meaning
	parts map[part]*core.Func
	context
}

// key is a definition in a copy of its module.
type key struct {
	copy any
	decl *syntax.Decl
	// relation is that of context.
	relation bool
}

// use is an expression with a meaning for its names.
type use struct {
	expr   *syntax.Expr
	locals *local
}

// part is a use of an expression in a temporal property.
type part struct {
	use
	at resolve.Place
	// rigid is the last local of a quantifier around it.
	rigid *meaning
}

// home is where a variable is.
type home struct {
	at   resolve.Place
	decl *syntax.Decl
}

type function struct {
	*core.Func
	lacks syntax.Errors
}

// context belongs to the definition of a module that is translated now.
type context struct {
	// calls are the calls that are written out around the current expression, from the outside to the inside.
	calls []syntax.Span
	// temporal is true inside a temporal definition.
	temporal bool
	// byName is true where a name stands for its expression, and not for the value that this had. So a definition or an argument is translated again at each use.
	byName bool
	// relation is true in a condition on a step. There, an action is a condition on two states, so an expression has another translation.
	relation bool
	// asTemporal is the first call in the definition that makes something temporal of an action.
	asTemporal *syntax.Expr
	// depends are the parameters of which a check needs to know more, and assigns those that are assigned to.
	depends, assigns map[*syntax.Param]bool
	// without has what a parameter must not do.
	without map[atom]bool
	// epoch is the state of a run in which the current expression is evaluated, as a number. The next one has another number.
	epoch, epochs int
}

func newContext() context {
	return context{depends: map[*syntax.Param]bool{}, assigns: map[*syntax.Param]bool{}, without: map[atom]bool{}}
}

// needs notes that a check depends on what the parameters in some sets do.
func (b *builder) needs(sets ...set) {
	for _, s := range sets {
		for _, a := range s {
			if a.v == nil {
				b.depends[a.param] = true
			}
		}
	}
}

// next goes on to another state.
func (b *builder) next() {
	b.epochs++
	b.epoch = b.epochs
}

func newBuilder(p *resolve.Program, info *types.Info) *builder {
	b := &builder{
		p: p, info: info, roots: map[*resolve.Module]resolve.Place{}, modules: map[*syntax.Decl]*resolve.Module{}, summaries: map[*syntax.Decl]*summary{},
		checked: map[*syntax.Decl]bool{}, modes: map[*syntax.Expr]set{}, formal: map[use]bool{}, home: map[*core.Var]home{}, context: newContext(),
	}
	b.reset()
	for _, m := range p.Modules {
		b.roots[m] = p.Root(m)
		for _, d := range m.Decls {
			b.modules[d] = m
		}
	}
	return b
}

func (b *builder) reset() {
	b.vars, b.order, b.names, b.funcs = map[key]*core.Var{}, nil, map[string]bool{}, map[key]*function{}
	b.defined, b.named = map[key]bool{}, nil
	b.assumed, b.assumptions = map[resolve.Place]bool{}, nil
}

func (b *builder) fail(at syntax.Span, code, format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	if len(b.calls) > 0 {
		// The call has the wrong arguments.
		msg = fmt.Sprintf("%s, at %v", msg, at.Pos)
		at = b.calls[0]
	}
	panic(&syntax.Error{Span: at, Code: code, Msg: msg})
}

// guard runs a function up to the first mistake, in a context of its own.
func (b *builder) guard(f func()) (ok bool) {
	outer := b.context
	b.context = newContext()
	size := b.size
	defer func() {
		b.context, b.size = outer, size
		switch r := recover().(type) {
		case nil:
		case *syntax.Error:
			b.errs = append(b.errs, r)
			ok = false
		default:
			panic(r)
		}
	}()
	f()
	return true
}

// scope gives the names in an expression their meaning.
type scope struct {
	at     resolve.Place
	locals *local
}

type local struct {
	name any // *syntax.Param or *syntax.Decl
	is   *meaning
	up   *local
}

func (s scope) with(name any, is *meaning) scope { return scope{s.at, &local{name, is, s.locals}} }

func (s scope) find(name any) *meaning {
	for l := s.locals; l != nil; l = l.up {
		if l.name == name {
			return l.is
		}
	}
	panic(fmt.Sprintf("a name has no meaning: %v", name))
}

// known puts in what the parameters are, as far as the scope knows them.
func (s scope) known(from set) (out set) {
	for _, a := range from {
		is := set{a}
		for l := s.locals; l != nil && a.param != nil; l = l.up {
			if l.name == a.param {
				is = l.is.effect.sets[a.of]
				break
			}
		}
		out = union(out, is)
	}
	return out
}

// result is a translated expression.
type result struct {
	// value is nil if the expression is an action or temporal.
	value core.Value
	// action is there if the expression does something else in the place of an action than its value says. For any other expression, that is a condition.
	action core.Action
	effect effect
	// live is true if the value depends on the state in which it is evaluated.
	live bool
	// variable is there for the name of a variable, and param for that of a parameter which can be one.
	variable *core.Var
	param    *syntax.Param
}

// never stands for an expression that nothing evaluates.
var never = &core.Op{Name: "never"}

var broken = result{value: never, effect: effect{unknown: true}}

func (r result) isValue() bool {
	return r.value != nil && len(r.effect.sets[update]) == 0 && len(r.effect.sets[choice]) == 0
}

// asAction returns nil if the expression is temporal.
func (r result) asAction() core.Action {
	if r.action == nil && r.value != nil {
		return &core.Guard{Cond: r.value}
	}
	return r.action
}

// meaning is what a name inside an expression stands for. It is one of an operator, a variable, a local and an expression.
type meaning struct {
	operator *operator

	variable *core.Var
	// later is the value of the variable at the call. Something needs it if later.local is there.
	later *binding

	local *core.Local
	// definition is there if the local is a definition, and not a parameter or an element.
	definition *binding
	// param is there for a parameter of which nothing is known.
	param *syntax.Param

	// expr is evaluated where the name is used.
	expr *byName

	effect effect
	// live is true for a definition whose value depends on the state.
	live bool
	// epoch is where the definition or the call is.
	epoch int
}

type byName struct {
	// name is that of a definition. An argument has none.
	name string
	// temporal is true if the definition has this qualifier.
	temporal bool
	expr     *syntax.Expr
	in       scope
	// first is a translation at the place of the definition, and relation is that of context there. The first use where this is the same can take it, and any other one needs locals of its own.
	first    *result
	relation bool
	used     bool
	// moves is true if it goes on to another state.
	moves bool
	// untranslated is true for an argument in a temporal formula. It has no first translation.
	untranslated bool
}

// binding is a local around an expression. It is only needed if local is there.
type binding struct {
	local *core.Local
	is    core.Value
	when  core.When
}

func wrap(r result, bindings []*binding) result {
	for _, b := range slices.Backward(bindings) {
		if b.local == nil {
			continue
		}
		if r.value != nil {
			r.value = &core.Let{Local: b.local, Is: b.is, When: b.when, In: r.value}
		}
		if r.action != nil {
			r.action = &core.LetAction{Local: b.local, Is: b.is, When: b.when, In: r.action}
		}
	}
	r.variable, r.param = nil, nil
	return r
}

// variable returns the variable of a declaration.
func (b *builder) variable(at resolve.Place, d *syntax.Decl) *core.Var {
	k := key{copy: at.Copy(), decl: d}
	if v := b.vars[k]; v != nil {
		return v
	}
	name := at.Name(d.Name)
	if b.names[name] {
		// Quint would mix up the two.
		name = at.Name(at.Module().Name + "::" + d.Name)
	}
	for base, i := name, 2; b.names[name]; i++ {
		name = fmt.Sprintf("%s#%d", base, i)
	}
	b.names[name] = true
	v := &core.Var{Name: name, Short: at.Short(d.Name), Index: len(b.order)}
	b.order = append(b.order, v)
	b.vars[k], b.home[v] = v, home{at, d}
	return v
}

func isOperator(t *types.Type) bool { return t != nil && t.Value().Kind == syntax.OperType }

// grow counts an expression.
func (b *builder) grow(e *syntax.Expr) {
	if b.size++; b.size > maxSize {
		b.fail(e.Span, "QNT501", "with all calls written out, this has more than %d expressions, which is too large for goint", maxSize)
	}
}

func (b *builder) expr(e *syntax.Expr, in scope) result {
	b.grow(e)
	if b.byName && !b.isFormal(e, in) {
		// It is evaluated in one state, so the names inside have one value.
		b.byName = false
		defer func() { b.byName = true }()
	}
	switch e.Kind {
	case syntax.Bool:
		return result{value: &core.Lit{Is: value.Bool(e.Bool)}}
	case syntax.Int:
		return result{value: &core.Lit{Is: value.FromBig(e.Int)}}
	case syntax.Str:
		return result{value: &core.Lit{Is: value.NewStr(e.Name)}}
	case syntax.Name:
		return b.name(e, in)
	case syntax.Let:
		return b.let(e, in)
	case syntax.App:
		return b.app(e, in)
	default:
		b.fail(e.Span, "QNT000", "an operator is no value")
		return broken
	}
}

func (b *builder) name(e *syntax.Expr, in scope) result {
	ref := b.p.Refs[e]
	switch {
	case ref == nil:
		switch e.Name {
		case "Int":
			return result{value: &core.Lit{Is: value.Integers}}
		case "Nat":
			return result{value: &core.Lit{Is: value.Naturals}}
		}
		return result{value: &core.Lit{Is: booleans}}
	case ref.Param != nil || ref.Local():
		return b.use(in.find(localOf(ref)), e.Span)
	}
	at, d := b.p.Follow(in.at, ref), ref.Decl
	b.reach(at)
	switch d.Kind {
	case syntax.Var:
		v := b.variable(at, d)
		return b.read(v, e.Span)
	case syntax.Const:
		return b.constant(at, d, e.Span)
	}
	return b.call(at, d, nil, e.Span)
}

func (b *builder) read(v *core.Var, at syntax.Span) result {
	out := result{value: &core.Read{Var: v, Pos: at.Pos}, live: true, variable: v}
	out.effect.sets[read] = set{{v: v}}
	return out
}

// use returns what a local name stands for.
func (b *builder) use(m *meaning, at syntax.Span) result {
	switch {
	case m.operator != nil:
		b.fail(at, "QNT000", "an operator is no value")
	case m.variable != nil:
		out := b.read(m.variable, at)
		if m.epoch != b.epoch {
			if m.later.local == nil {
				m.later.local = &core.Local{Name: m.variable.Name}
			}
			out.value, out.live = &core.Get{Local: m.later.local}, false
		}
		return out
	case m.definition != nil && m.live && m.epoch != b.epoch:
		m.definition.when = core.Kept
		return result{value: &core.Get{Local: m.local}, effect: m.effect}
	case m.expr != nil:
		x := m.expr
		var r result
		if x.first == nil || x.used || x.relation != b.relation || m.epoch != b.epoch {
			r = b.expr(x.expr, x.in)
		} else if r, x.used = *x.first, true; x.moves {
			b.next()
		}
		if x.name != "" {
			r = named(r, core.Written{Name: x.name, Pos: at.Pos})
			r.effect.addMode(x.temporal)
		}
		return r
	}
	return result{value: &core.Get{Local: m.local}, effect: m.effect, live: m.live, param: m.param}
}

func (b *builder) constant(at resolve.Place, d *syntax.Decl, span syntax.Span) result {
	if !b.program {
		return result{value: never}
	}
	k := key{copy: at.Copy(), decl: d}
	expr, in := at.Constant(d)
	if expr == nil {
		b.need(syntax.Errors{{Span: span, Code: "QNT500", Msg: fmt.Sprintf("Uninitialized const %s. Use: import %s(%s=<value>).*", d.Name, at.Module().Name, d.Name)}})
		return result{value: never}
	}
	f := b.function(k, b.nameOf(at, d), d.Pos, func(f *core.Func) { f.Value = b.expr(expr, scope{at: in}).value })
	return result{value: &core.Call{Func: f, Pos: span.Pos}}
}

// nameOf notes that the program has a definition of a module, and returns its name.
func (b *builder) nameOf(at resolve.Place, d *syntax.Decl) string {
	name := at.Name(d.Name)
	if k := (key{copy: at.Copy(), decl: d}); b.program && !b.defined[k] {
		b.defined[k] = true
		b.named = append(b.named, name)
	}
	return name
}

// need adds errors that are not known yet.
func (b *builder) need(errs syntax.Errors) {
	for _, e := range errs {
		if !slices.Contains(b.lacks, e) {
			b.lacks = append(b.lacks, e)
		}
	}
}

// function translates a definition of a module once.
func (b *builder) function(k key, name string, pos syntax.Pos, fill func(*core.Func)) *core.Func {
	if f := b.funcs[k]; f != nil {
		b.need(f.lacks)
		return f.Func
	}
	f := &function{Func: &core.Func{Name: name, Pos: pos}}
	outer, size, lacks := b.context, b.size, b.lacks
	b.context, b.size, b.lacks = newContext(), 0, nil
	fill(f.Func)
	f.lacks = b.lacks
	b.context, b.size, b.lacks = outer, size, lacks
	b.need(f.lacks)
	b.funcs[k] = f
	return f.Func
}

func (b *builder) let(e *syntax.Expr, in scope) result {
	d := e.Def
	if d.Qualifier != "nondet" {
		m, bindings := b.define(d, in)
		return wrap(b.expr(e.Body, in.with(d, m)), bindings)
	}
	if !b.isPick(d.Expr) {
		b.fail(d.Expr.Span, "QNT204", "nondet %s must be the oneOf of a set", d.Name)
	}
	if d.Expr.Name != "oneOf" && b.program {
		b.fail(d.Expr.Span, "QNT501", "the operator %s is not supported: it is only for Apalache", d.Expr.Name)
	}
	first := !b.checked[d]
	b.checked[d] = true
	of := b.expr(d.Expr.Args[0], in)
	usually := b.flows("oneOf", []effect{of.effect}, places{d.Expr.Span, []arg{{expr: d.Expr.Args[0]}}})
	// An action can get a value in the Temporal mode from its caller, such as next(x). So only what is written here counts. The first translation is that of the definition by itself, without a caller.
	written := func(e effect) effect {
		e.sets[mode] = e.sets[mode].known()
		return e
	}
	if first {
		b.noMode(written(of.effect), d.Expr.Span, fmt.Sprintf("nondet %s needs a set of values", d.Name), "")
		b.check(d, signature{effect: usually})
	}
	if t := b.info.Exprs[e.Body]; t != nil && t.Value().Kind != syntax.BoolType {
		b.fail(e.Body.Span, "QNT205", "after nondet %s, there must be an action or a condition, but this has the type %s", d.Name, t.Value())
	}
	m := &meaning{local: &core.Local{Name: d.Name}, effect: usually}
	body := b.expr(e.Body, in.with(d, m))
	if first {
		b.noMode(written(body.effect), e.Body.Span, fmt.Sprintf("after nondet %s, there must be an action", d.Name), ". In a temporal formula, use exists or forall")
	}
	if body.effect.unknown {
		return broken
	}
	out := result{effect: body.effect, live: true}
	out.effect.sets[choice] = union(out.effect.sets[choice], set{{v: chosen}})
	if a := body.asAction(); a != nil && of.value != nil {
		out.action = &core.Pick{Local: m.local, Of: of.value, In: a, Pos: d.Pos}
	}
	if b.relation && body.value != nil && of.value != nil {
		out.value = &core.Over{Name: "exists", Args: []core.Value{of.value}, Func: core.Lambda{Params: []*core.Local{m.local}, Body: body.value}, Pos: d.Pos}
	}
	return out
}

// isPick reports whether an expression is what a nondet can have.
func (b *builder) isPick(e *syntax.Expr) bool {
	return e.Kind == syntax.App && b.p.Refs[e] == nil && (e.Name == "oneOf" || e.Name == "apalache::generate")
}

// isAction reports whether each use of a definition does what it says, and is not only its value.
func isAction(d *syntax.Decl) bool {
	return d.Qualifier == "action" || d.Qualifier == "run" || d.Qualifier == "temporal"
}

// define returns what a definition inside an expression means there, and the locals that it needs.
func (b *builder) define(d *syntax.Decl, in scope) (*meaning, []*binding) {
	if d.Qualifier == "nondet" {
		b.fail(d.Span, "QNT205", "after nondet %s, there must be an action or a condition, and not an operator", d.Name)
	}
	first := !b.checked[d]
	b.checked[d] = true
	temporal, asTemporal, epoch := b.temporal, b.asTemporal, b.epoch
	b.temporal, b.asTemporal = d.Qualifier == "temporal", nil
	defer func() { b.temporal, b.asTemporal, b.epoch = temporal, asTemporal, epoch }()
	if t := b.info.Decls[d]; b.givesOperator(d.Expr, t, in) {
		o := b.operator(d.Expr, in, false)
		if first && isOperator(t) {
			b.check(d, b.alone(o, t))
		}
		bindings := o.bindings
		o.bindings, o.temporal = nil, o.temporal || d.Qualifier == "temporal"
		return &meaning{operator: o}, bindings
	}
	if b.byName || b.program && d.Qualifier == "temporal" {
		// A temporal formula has no value, so this must not matter if nothing uses the definition.
		return &meaning{expr: &byName{name: d.Name, temporal: d.Qualifier == "temporal", expr: d.Expr, in: in}}, nil
	}
	r := b.expr(d.Expr, in)
	if first {
		b.checkResult(d, r)
	}
	m := &meaning{effect: r.effect, live: r.live, epoch: epoch}
	if isAction(d) || !r.isValue() {
		m.expr = &byName{name: d.Name, temporal: d.Qualifier == "temporal", expr: d.Expr, in: in, first: &r, relation: b.relation, moves: b.epoch != epoch}
		return m, nil
	}
	m.local = &core.Local{Name: d.Name}
	m.definition = &binding{local: m.local, is: r.value}
	return m, []*binding{m.definition}
}

// checkResult checks a definition that is no operator.
func (b *builder) checkResult(d *syntax.Decl, r result) {
	b.check(d, signature{effect: r.effect})
	if !isAction(d) && r.value == nil && !r.effect.unknown {
		b.fail(d.Span, "QNT200", "%s %s is an action or a run, so its qualifier must be action or run", resolve.Kind(d), d.Name)
	}
}

func (b *builder) app(e *syntax.Expr, in scope) result {
	if b.isPick(e) {
		b.fail(e.Span, "QNT203", "%s can only be used in the definition of a nondet", e.Name)
	}
	args := make([]arg, len(e.Args))
	for i, a := range e.Args {
		args[i] = arg{expr: a, in: in}
	}
	o := b.operator(e, in, true)
	return wrap(b.apply(o, args, e.Span, e), o.bindings)
}
