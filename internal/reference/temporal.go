package reference

import (
	"slices"

	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// Path is a behavior: some states, and after the last one again those from Back on, forever. A state can follow itself.
type Path struct {
	States []State
	Back   int
}

// after returns the place after a place.
func (p *Path) after(at int) int {
	if at+1 < len(p.States) {
		return at + 1
	}
	return p.Back
}

// Holds reports whether a condition that is a temporal property is true for a behavior. These are the rules, and docs/temporal.md has more about them:
//
//   - A name stands for its expression, at each place where that is evaluated. So does an argument.
//   - An action is a condition on two states: an assignment compares, any{} is an or, all{} is an and, and nondet is an exists.
//   - An action can be taken in a state if it has an outcome that changes the variables, whatever the step of the spec is. It follows the rules of actions there, and a mistake in it counts.
//   - The value may be there although a condition has a mistake in some state. Mistake finds these.
//
// If nothing uses an argument, a mistake in it does not count. goint reports it.
func (s *Spec) Holds(condition int, p Path) (holds bool, err error) {
	var o outcomes
	s.tried = 0
	o.try(func() {
		holds = truth(s.value(s.p.Conditions[condition].Expr, scope{}, world{cur: p.States[0], path: &p}))
	})
	return holds, o.err()
}

// temporal are the operators that make an expression a temporal formula.
var temporal = map[string]bool{
	"always": true, "eventually": true, "leadsTo": true, "orKeep": true, "mustChange": true, "enabled": true, "weakFair": true, "strongFair": true,
}

// Mistake returns a mistake in a temporal property for a step, or nil. A property has no value if one of its conditions has a mistake in a state that can be reached, also if the rest of the
// formula says that the condition does not matter there. A condition is a part without temporal operators. That of orKeep and mustChange only counts for steps that change something.
func (s *Spec) Mistake(condition int, from, to State) error {
	var o outcomes
	s.tried = 0
	o.try(func() {
		s.visit(meaning{expr: s.p.Conditions[condition].Expr}, world{cur: from, path: &Path{States: []State{from, to}, Back: 1}})
	})
	return o.err()
}

// visit evaluates every condition of a formula.
func (s *Spec) visit(m meaning, w world) {
	if m.expr == nil || !s.uses(s.timed, m.expr, m.in) {
		s.valueOf(m, w)
		return
	}
	switch e := m.expr; e.Kind {
	case syntax.Name:
		s.visit(s.lookup(e, m.in), w)
		return
	case syntax.Let:
		s.visit(meaning{expr: e.Body, in: m.in.with(e.Def, define(e.Def, m.in, w))}, w)
		return
	}
	o, args := s.callee(m.expr, m.in, w)
	switch o.builtin {
	case "":
		s.visit(meaning{expr: o.body, in: o.enter(args)}, w)
	case "and", "or", "not", "implies", "iff", "ite", "always", "eventually", "leadsTo":
		for _, a := range args {
			s.visit(a, w)
		}
	case "forall", "exists":
		each := s.operator(args[1], w)
		for v := range s.valueOf(args[0], w).(value.Set).All() {
			s.visit(meaning{expr: each.body, in: each.enter([]meaning{{val: v}})}, w)
		}
	case "weakFair", "strongFair":
		s.call(operator{builtin: "enabled"}, args, w)
		s.call(operator{builtin: "mustChange"}, args, w)
	default:
		s.call(o, args, w)
	}
}

// moment is the world at another place of the same behavior.
func (w world) moment(at int) world { return world{cur: w.path.States[at], path: w.path, at: at} }

// temporal returns the value of a call of a built-in operator, if this is one for behaviors or an assignment.
func (s *Spec) temporal(name string, args []meaning, w world) (v value.Value, ok bool) {
	is := func(i int, w world) bool { return truth(s.valueOf(args[i], w)) }
	// places returns the places from one on, each of them once. loop are those that come again and again.
	places := func(from int) (rest []int) {
		for !slices.Contains(rest, from) {
			rest = append(rest, from)
			from = w.path.after(from)
		}
		return rest
	}
	loop := places(w.path.Back)
	all := func(places []int, p func(world) bool) bool {
		return !slices.ContainsFunc(places, func(at int) bool { return !p(w.moment(at)) })
	}
	some := func(places []int, p func(world) bool) bool {
		return !all(places, func(w world) bool { return !p(w) })
	}
	next := func(w world) world { return w.moment(w.path.after(w.at)) }
	changes := func(w world) bool {
		return !value.Equal(s.valueOf(args[1], w), s.valueOf(args[1], next(w)))
	}
	// Nothing asks for the action if the step does not change the variables. It could have no answer for a step that the spec does not make.
	takes := func(w world) bool { return changes(w) && is(0, w) }
	can := func(w world) bool { return s.can(args[0], args[1:], w) }
	var out bool
	switch name {
	case "always":
		out = all(places(w.at), func(w world) bool { return is(0, w) })
	case "eventually":
		out = some(places(w.at), func(w world) bool { return is(0, w) })
	case "leadsTo":
		out = all(places(w.at), func(here world) bool {
			return !is(0, here) || some(places(here.at), func(w world) bool { return is(1, w) })
		})
	case "next":
		return s.valueOf(args[0], next(w)), true
	case "orKeep":
		out = !changes(w) || is(0, w)
	case "mustChange":
		out = takes(w)
	case "enabled":
		out = can(w)
	case "weakFair":
		out = some(loop, func(w world) bool { return !can(w) || takes(w) })
	case "strongFair":
		out = !some(loop, can) || some(loop, takes)
	case "assign":
		out = value.Equal(s.valueOf(args[0], next(w)), s.valueOf(args[1], w))
	default:
		return nil, false
	}
	return value.Bool(out), true
}

// can reports whether an action is possible in a state. With an expression after it, the action must also change its value. Without one, a mistake counts only if there is no way to take it: TLC and goint stop at the
// first way that they find.
func (s *Spec) can(action meaning, changes []meaning, w world) bool {
	o := s.outcomesOf(action, world{cur: w.cur})
	if len(o.wrong) > 0 && (len(changes) > 0 || len(o.yes.list) == 0) {
		panic(o.wrong[0])
	}
	return slices.ContainsFunc(o.yes.list, func(way world) bool {
		for _, e := range changes {
			// The action may leave a variable open. If e has it, this is a mistake.
			if value.Equal(s.valueOf(e, w), s.valueOf(e, world{cur: way.next, path: w.path})) {
				return false
			}
		}
		return true
	})
}

// chosen is the value of a nondet in a condition on two states.
func (s *Spec) chosen(e *syntax.Expr, in scope, w world) value.Value {
	found := false
	for v := range s.value(e.Def.Expr.Args[0], in, w).(value.Set).All() {
		found = truth(s.value(e.Body, in.with(e.Def, meaning{val: v}), w)) || found
	}
	return value.Bool(found)
}
