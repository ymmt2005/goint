// Package reference says what a spec means, in the simplest way, to check the evaluator that goint uses. Only tests need it.
//
// It interprets the source as it is after the check of its types. It has no optimizations, copies or parallel parts, and shares only the built-in operators and the
// values with the evaluator. If there are too many ways, the result is the mistake TooMany. These are its rules:
//
//   - A definition, also one inside an expression, is a name for its expression. A mistake in it counts only if something uses it.
//   - An argument that is a value is evaluated at the call, also if nothing uses it.
//   - An argument that is an action or an operator has its meaning where the body uses it, with the names from the place of the call.
//   - An argument that is a variable is also that variable, so the body can assign to it. Its value is that at the call, and can be missing if nothing reads it.
//   - and, or, implies, if and match evaluate their parts from left to right, and stop when the result is known. So do all and any inside a value. Every other
//     operator evaluates all its arguments first. exists and forall ask for each element.
//   - A run goes through several states. A definition inside an expression has the value of the state in which the run comes to its place, also if a later state uses it. An
//     action, a run or an operator has the state of the use.
//   - An action gives every way to take it. See outcomes.
//   - A temporal property is true or false for a behavior. See Holds.
package reference

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/builtin"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
	"github.com/ymmt2005/goint/internal/value"
)

// Spec is a program that With or WithTests of package resolve returned. A condition is one of its Conditions, by the number.
type Spec struct {
	p             *resolve.Program
	info          *types.Info
	acting, timed uses
	// tried counts the ways of the current call.
	tried int
	// Forgot says that the current call passed a variable without a value. If nothing assigns to the parameter, goint may read it at the call, as Quint does, or when something needs it.
	Forgot bool
}

// New returns the meaning of a program.
func New(p *resolve.Program, info *types.Info) *Spec {
	return &Spec{p: p, info: info, acting: uses{actions, map[*syntax.Expr]bool{}}, timed: uses{temporal, map[*syntax.Expr]bool{}}}
}

// State has the values of the variables. The name of one has the places of the instances that lead to it.
type State map[string]value.Value

func (s State) String() string {
	var b strings.Builder
	for _, name := range slices.Sorted(maps.Keys(s)) {
		fmt.Fprintf(&b, "%s = %v; ", name, s[name])
	}
	return b.String()
}

// world is where a run is: the current state, and what the actions since then have assigned.
type world struct {
	cur, next State
	// path is the behavior of a temporal formula, and at is the place in it. Otherwise, it is nil.
	path *Path
	at   int
}

func (w world) String() string { return fmt.Sprint(w.cur, "| ", w.next) }

// scope gives the names in an expression their meaning.
type scope struct {
	// instances lead to the module of the expression.
	instances []*syntax.Decl
	locals    *local
}

// local is a parameter or a definition around an expression.
type local struct {
	name any // *syntax.Param or *syntax.Decl
	is   meaning
	up   *local
}

func (s scope) with(name any, is meaning) scope {
	return scope{s.instances, &local{name, is, s.locals}}
}

func (s scope) find(name any) meaning {
	for l := s.locals; l != nil; l = l.up {
		if l.name == name {
			return l.is
		}
	}
	panic(fmt.Sprintf("a name has no meaning: %v", name))
}

// meaning is what a name or an argument stands for: an expression with the meaning of its names, a value, a variable or a built-in operator.
type meaning struct {
	expr *syntax.Expr
	in   scope
	// val is also the value of a variable at the call, if it is an argument and has one.
	val      value.Value
	variable string
	// passed says that the variable is an argument. If it has no value at the call, it does not get that of a later state.
	passed  bool
	builtin string
	// place is where the run was at a definition inside an expression that is no action.
	place *world
}

// define returns the meaning of a definition inside an expression.
func define(d *syntax.Decl, in scope, w world) meaning {
	if d.Qualifier == "action" || d.Qualifier == "run" || w.path != nil {
		return meaning{expr: d.Expr, in: in}
	}
	return meaning{expr: d.Expr, in: in, place: &w}
}

func (s *Spec) lookup(e *syntax.Expr, in scope) meaning {
	ref := s.p.Refs[e]
	switch {
	case ref == nil:
		return meaning{builtin: e.Name}
	case ref.Param != nil:
		return in.find(ref.Param)
	case ref.Local():
		return in.find(ref.Decl)
	}
	to := slices.Concat(in.instances, ref.Instances())
	switch d := ref.Decl; d.Kind {
	case syntax.Var:
		var name strings.Builder
		for _, i := range to {
			fmt.Fprintf(&name, "%v ", i.Pos)
		}
		return meaning{variable: fmt.Sprintf("%s%v %s", name.String(), d.Pos, d.Name)}
	case syntax.Const:
		expr, at := s.p.Override(to, d)
		if expr == nil {
			value.Fail("QNT500", "The constant %s has no value", d.Name)
		}
		return meaning{expr: expr, in: scope{instances: at}}
	default:
		return meaning{expr: d.Expr, in: scope{instances: to}}
	}
}

// operator is something to call.
type operator struct {
	params  []syntax.Param
	body    *syntax.Expr
	in      scope
	builtin string
}

func (s *Spec) operator(m meaning, w world) operator {
	// A definition around an operator has the state of the place where the operator is written. In a definition of a module, that is the state of the call.
	place := w
	for {
		switch e := m.expr; {
		case m.builtin != "":
			return operator{builtin: m.builtin}
		case e == nil:
			value.Fail("QNT501", "A value is no operator")
		case e.Kind == syntax.Lambda:
			return operator{params: e.Params, body: e.Body, in: m.in}
		case e.Kind == syntax.Name:
			if m = s.lookup(e, m.in); m.place != nil {
				place = *m.place
			} else {
				place = w
			}
		case e.Kind == syntax.Let:
			m.expr, m.in = e.Body, m.in.with(e.Def, define(e.Def, m.in, place))
		default:
			value.Fail("QNT501", "The result of an operator cannot be an operator")
		}
	}
}

// enter returns the scope of the body in a call.
func (o operator) enter(args []meaning) scope {
	in := o.in
	for i := range o.params {
		in = in.with(&o.params[i], args[i])
	}
	return in
}

// callee returns what an application calls, with the arguments.
func (s *Spec) callee(e *syntax.Expr, in scope, w world) (operator, []meaning) {
	m := s.lookup(e, in)
	at := w
	if m.place != nil {
		at = *m.place
	}
	o := s.operator(m, at)
	args := make([]meaning, len(e.Args))
	for i, a := range e.Args {
		args[i] = meaning{expr: a, in: in}
		if o.builtin == "" {
			args[i] = s.pass(a, in, w)
		}
	}
	return o, args
}

// pass returns what a parameter stands for.
func (s *Spec) pass(e *syntax.Expr, in scope, w world) meaning {
	if t := s.info.Exprs[e]; t != nil && t.Value().Kind == syntax.OperType {
		for e.Kind == syntax.Let {
			e, in = e.Body, in.with(e.Def, define(e.Def, in, w))
		}
		return meaning{expr: e, in: in}
	}
	if e.Kind == syntax.Name {
		if ref := s.p.Refs[e]; ref != nil && ref.Param != nil {
			return in.find(ref.Param)
		}
		if m := s.lookup(e, in); m.variable != "" && w.path == nil {
			m.val, m.passed = w.cur[m.variable], true
			s.Forgot = s.Forgot || m.val == nil
			return m
		}
	}
	if w.path != nil || s.acts(e, in) {
		return meaning{expr: e, in: in}
	}
	return meaning{val: s.value(e, in, w)}
}

// actions are the operators that make an expression an action, or a part of a run.
var actions = map[string]bool{"assign": true, "oneOf": true, "then": true, "expect": true, "reps": true, "fail": true}

// acts reports whether an expression does something, and does not only have a value.
func (s *Spec) acts(e *syntax.Expr, in scope) bool { return s.uses(s.acting, e, in) }

// uses are some built-in operators that an expression can use.
type uses struct {
	of map[string]bool
	// never has the expressions that surely use none of them, whatever the names around them mean.
	never map[*syntax.Expr]bool
}

// uses reports whether an expression uses one of some built-in operators, also by the definitions and the arguments that it names.
func (s *Spec) uses(some uses, e *syntax.Expr, in scope) bool {
	if some.never[e] {
		return false
	}
	found, never := false, true
	add := func(e *syntax.Expr, in scope) {
		found = found || s.uses(some, e, in)
		never = never && some.never[e]
	}
	switch e.Kind {
	case syntax.Name, syntax.App:
		if ref := s.p.Refs[e]; ref == nil {
			found = some.of[e.Name]
		} else if ref.Decl == nil || ref.Local() || ref.Decl.Kind == syntax.Const {
			never = false
			if m := s.lookup(e, in); m.expr != nil {
				found = s.uses(some, m.expr, m.in)
			} else {
				found = some.of[m.builtin]
			}
		} else if ref.Decl.Kind == syntax.OpDef {
			m := s.lookup(e, in)
			add(m.expr, m.in)
		}
		for _, a := range e.Args {
			add(a, in)
		}
	case syntax.Lambda:
		for i := range e.Params {
			// The body gets a value for it.
			in = in.with(&e.Params[i], meaning{val: value.Bool(false)})
		}
		add(e.Body, in)
	case syntax.Let:
		add(e.Def.Expr, in)
		add(e.Body, in.with(e.Def, meaning{expr: e.Def.Expr, in: in}))
	}
	if !found && never {
		some.never[e] = true
	}
	return found
}

// valueOf returns the value of what a name stands for.
func (s *Spec) valueOf(m meaning, w world) value.Value {
	switch {
	case m.val != nil:
		return m.val
	case m.variable != "":
		v := w.cur[m.variable]
		if v == nil || m.passed {
			value.Fail("QNT502", "Variable %s is not set", m.variable)
		}
		return v
	case m.expr != nil:
		if m.place != nil {
			w = *m.place
		}
		return s.value(m.expr, m.in, w)
	}
	switch m.builtin {
	case "Int":
		return value.Integers
	case "Nat":
		return value.Naturals
	case "Bool":
		return value.NewSet(value.Bool(false), value.Bool(true))
	}
	value.Fail("QNT501", "The operator %s is no value", m.builtin)
	return nil
}

func truth(v value.Value) bool { return bool(v.(value.Bool)) }

func (s *Spec) value(e *syntax.Expr, in scope, w world) value.Value {
	switch e.Kind {
	case syntax.Bool:
		return value.Bool(e.Bool)
	case syntax.Int:
		return value.FromBig(e.Int)
	case syntax.Str:
		return value.NewStr(e.Name)
	case syntax.Name:
		return s.valueOf(s.lookup(e, in), w)
	case syntax.Let:
		if e.Def.Qualifier == "nondet" && w.path != nil {
			return s.chosen(e, in, w)
		} else if e.Def.Qualifier == "nondet" {
			value.Fail("QNT200", "Only an action can have a nondet")
		}
		return s.value(e.Body, in.with(e.Def, define(e.Def, in, w)), w)
	case syntax.App:
		o, args := s.callee(e, in, w)
		return s.call(o, args, w)
	default:
		value.Fail("QNT501", "An operator is no value")
		return nil
	}
}

func (s *Spec) call(o operator, args []meaning, w world) value.Value {
	if o.builtin == "" {
		return s.value(o.body, o.enter(args), w)
	}
	if w.path != nil {
		if v, ok := s.temporal(o.builtin, args, w); ok {
			return v
		}
	}
	is := func(i int) bool { return truth(s.valueOf(args[i], w)) }
	// until gives stop as soon as a part has that value.
	until := func(stop bool) value.Value {
		for i := range args {
			if is(i) == stop {
				return value.Bool(stop)
			}
		}
		return value.Bool(!stop)
	}
	switch o.builtin {
	case "and", "actionAll":
		return until(false)
	case "or", "actionAny":
		return until(true)
	case "implies":
		return value.Bool(!is(0) || is(1))
	case "ite":
		if is(0) {
			return s.valueOf(args[1], w)
		}
		return s.valueOf(args[2], w)
	case "matchVariant":
		body, in := s.match(args, w)
		return s.value(body, in, w)
	case "enabled":
		// This is inside an action, where TLC has a value for it, too.
		return value.Bool(s.can(args[0], nil, w))
	case "field":
		return s.valueOf(args[0], w).(*value.Record).Field(args[1].expr.Name)
	case "with":
		r := s.valueOf(args[0], w).(*value.Record)
		return r.With([]string{args[1].expr.Name}, []value.Value{s.valueOf(args[2], w)})
	case "Rec":
		var names []string
		vals := map[string]value.Value{}
		for i := 0; i < len(args); i += 2 {
			names = append(names, args[i].expr.Name)
			vals[args[i].expr.Name] = s.valueOf(args[i+1], w)
		}
		shape := value.ShapeOf(names...)
		var sorted []value.Value
		for _, n := range shape.Names() {
			sorted = append(sorted, vals[n])
		}
		return value.NewRecord(shape, sorted)
	case "exists", "forall":
		of, call := s.valueOf(args[0], w).(value.Set), s.callback(args[1], w)
		found := false
		for v := range of.All() {
			found = truth(call(v, nil)) == (o.builtin == "exists") || found
		}
		return value.Bool(found == (o.builtin == "exists"))
	}
	if f := builtin.Over[o.builtin]; f != nil {
		return f(s.valueOf(args[0], w), s.callback(args[1], w))
	}
	if f := builtin.OverTwo[o.builtin]; f != nil {
		a := s.valueOf(args[0], w)
		return f(a, s.valueOf(args[1], w), s.callback(args[2], w))
	}
	vs := make([]value.Value, len(args))
	strict := builtin.One[o.builtin] != nil || builtin.Two[o.builtin] != nil || builtin.Three[o.builtin] != nil || builtin.Many[o.builtin] != nil
	if !strict {
		value.Fail("QNT501", "%s has no value", o.builtin)
	}
	for i, a := range args {
		vs[i] = s.valueOf(a, w)
	}
	switch o.builtin {
	default:
		if f := builtin.One[o.builtin]; f != nil {
			return f(vs[0])
		}
		if f := builtin.Two[o.builtin]; f != nil {
			return f(vs[0], vs[1])
		}
		if f := builtin.Three[o.builtin]; f != nil {
			return f(vs[0], vs[1], vs[2])
		}
		return builtin.Many[o.builtin](vs)
	}
}

func (s *Spec) callback(m meaning, w world) builtin.Call {
	o := s.operator(m, w)
	return func(a, b value.Value) value.Value {
		if b == nil {
			return s.call(o, given([]value.Value{a}), w)
		}
		return s.call(o, given([]value.Value{a, b}), w)
	}
}

func given(vs []value.Value) []meaning {
	args := make([]meaning, len(vs))
	for i, v := range vs {
		args[i].val = v
	}
	return args
}

// match returns the body of the case that fits, and its scope.
func (s *Spec) match(args []meaning, w world) (*syntax.Expr, scope) {
	v := s.valueOf(args[0], w).(*value.Variant)
	for i := 1; i < len(args); i += 2 {
		if tag := args[i].expr.Name; tag == "_" || tag == v.Tag() {
			o := s.operator(args[i+1], w)
			return o.body, o.enter([]meaning{{val: v.Value()}})
		}
	}
	value.Fail("QNT505", "No match for variant %s", v.Tag())
	return nil, scope{}
}
