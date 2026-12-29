package reference

import (
	"errors"
	"slices"

	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// outcomes are all that an action or a run can do, whatever it chooses. Each way ends in true, false or a mistake.
//
// The ways that end in true are also the next states of goint verify, since it takes them all. A run takes one of them:
//
//   - any{} takes a part that is possible, and is false if none is.
//   - nondet takes an element for which the rest is possible. It is false if there is none, or if the set is too large to try more than one.
//   - all{} never goes back to an earlier part. So it is false as soon as a part is.
//   - What is false assigns nothing.
//   - a.then(b) goes on in the state that a makes. It is a mistake if a is false. The same holds for reps.
type outcomes struct {
	yes, no worlds
	wrong   []*value.Error
}

// worlds has no world twice.
type worlds struct {
	list []world
	seen map[string]bool
}

func (ws *worlds) add(w world) {
	key := w.String()
	if ws.seen[key] {
		return
	}
	if ws.seen == nil {
		ws.seen = map[string]bool{}
	}
	ws.seen[key] = true
	ws.list = append(ws.list, w)
}

func (o *outcomes) fail(code, format string, args ...any) {
	o.try(func() { value.Fail(code, format, args...) })
}

func (o *outcomes) mistake(e *value.Error) {
	if !slices.ContainsFunc(o.wrong, func(x *value.Error) bool { return *x == *e }) {
		o.wrong = append(o.wrong, e)
	}
}

// try runs a part, which ends if it has a mistake.
func (o *outcomes) try(f func()) {
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(*value.Error)
			if !ok {
				panic(r)
			}
			o.mistake(e)
		}
	}()
	f()
}

// each does something for each way in which a part is true, and takes over its mistakes.
func (o *outcomes) each(part outcomes, yes func(world)) {
	for _, e := range part.wrong {
		o.mistake(e)
	}
	for _, w := range part.yes.list {
		o.try(func() { yes(w) })
	}
}

func (o *outcomes) condition(v value.Value, w world) {
	if truth(v) {
		o.yes.add(w)
	} else {
		o.no.add(w)
	}
}

func (s *Spec) outcomes(e *syntax.Expr, in scope, w world) (o outcomes) {
	if s.tried++; s.tried > maxTries {
		o.fail(TooMany, "There are too many ways")
		return o
	}
	o.try(func() {
		switch {
		case e.Kind == syntax.Name:
			o = s.outcomesOf(s.lookup(e, in), w)
		case e.Kind == syntax.App:
			op, args := s.callee(e, in, w)
			o = s.do(op, args, w)
		case e.Kind == syntax.Let && e.Def.Qualifier == "nondet":
			o = s.nondet(e, in, w)
		case e.Kind == syntax.Let:
			o = s.outcomes(e.Body, in.with(e.Def, define(e.Def, in, w)), w)
		default:
			o.condition(s.value(e, in, w), w)
		}
	})
	return o
}

func (s *Spec) outcomesOf(m meaning, w world) (o outcomes) {
	if m.expr != nil && m.place == nil {
		return s.outcomes(m.expr, m.in, w)
	}
	o.try(func() { o.condition(s.valueOf(m, w), w) })
	return o
}

// TooMany is the code of a mistake that is none: the reference cannot try all ways.
const TooMany = "too many"

const maxChoices, maxTries = 20000, 300000

// tooMany reports whether a set has too many elements to try them. An infinite one has no size.
func tooMany(of value.Set) (yes bool) {
	defer func() { yes = yes || recover() != nil }()
	return value.CompareInt(of.Size(), value.Int(maxChoices)) > 0
}

func (s *Spec) nondet(e *syntax.Expr, in scope, w world) (o outcomes) {
	of := s.value(e.Def.Expr.Args[0], in, w).(value.Set)
	if tooMany(of) {
		value.Fail(TooMany, "A choice from %v", of)
	}
	few := true
	if !value.IsEmpty(of) {
		// Which numbers it draws makes no difference to that. It refuses some of the smallest ones.
		c := value.NewChoice(of, func() uint64 { return 1 << 63 })
		c.Next()
		_, few = c.Next()
		few = few || value.Equal(of.Size(), value.Int(1))
	}
	impossible := true
	for v := range of.All() {
		part := s.outcomes(e.Body, in.with(e.Def, meaning{val: v}), w)
		o.each(part, o.yes.add)
		if len(part.no.list) == 0 {
			impossible = false
		} else if !few {
			o.no.add(w)
		}
	}
	if impossible {
		o.no.add(w)
	}
	return o
}

// do calls an operator that may be an action.
func (s *Spec) do(op operator, args []meaning, w world) (o outcomes) {
	if op.builtin == "" {
		return s.outcomes(op.body, op.enter(args), w)
	}
	switch op.builtin {
	case "assign":
		to := args[0]
		for to.variable == "" {
			if to.expr == nil || to.expr.Kind != syntax.Name {
				value.Fail("QNT501", "Only a variable can be assigned to")
			}
			to = s.lookup(to.expr, to.in)
		}
		if w.next[to.variable] != nil {
			value.Fail("QNT502", "Variable %s is assigned twice in one step", to.variable)
		}
		next := State{to.variable: s.valueOf(args[1], w)}
		for name, v := range w.next {
			next[name] = v
		}
		o.yes.add(world{cur: w.cur, next: next})
	case "actionAll":
		ways := worlds{}
		ways.add(w)
		for _, a := range args {
			var then worlds
			for _, way := range ways.list {
				part := s.outcomesOf(a, way)
				o.each(part, then.add)
				if len(part.no.list) > 0 {
					o.no.add(w)
				}
			}
			ways = then
		}
		o.yes = ways
	case "actionAny":
		impossible := true
		for _, a := range args {
			part := s.outcomesOf(a, w)
			o.each(part, o.yes.add)
			impossible = impossible && len(part.no.list) > 0
		}
		if impossible {
			o.no.add(w)
		}
	case "ite":
		if truth(s.valueOf(args[0], w)) {
			return s.outcomesOf(args[1], w)
		}
		return s.outcomesOf(args[2], w)
	case "matchVariant":
		body, in := s.match(args, w)
		return s.outcomes(body, in, w)
	case "then":
		a := s.outcomesOf(args[0], w)
		if len(a.no.list) > 0 {
			o.fail("QNT513", "Cannot continue in then")
		}
		o.each(a, func(w world) {
			b := s.outcomesOf(args[1], w.after())
			o.each(b, o.yes.add)
			for _, w := range b.no.list {
				o.no.add(w)
			}
		})
	case "reps":
		times, f := s.valueOf(args[0], w), s.operator(args[1], w)
		ways := worlds{}
		ways.add(w)
		for i := value.Value(value.Int(0)); value.CompareInt(i, times) < 0; i = value.Add(i, value.Int(1)) {
			var then worlds
			for _, way := range ways.list {
				if i != value.Int(0) {
					way = way.after()
				}
				part := s.do(f, given([]value.Value{i}), way)
				o.each(part, then.add)
				if len(part.no.list) > 0 {
					o.fail("QNT513", "Cannot continue in reps")
				}
			}
			ways = then
		}
		o.yes = ways
	case "expect":
		a := s.outcomesOf(args[0], w)
		if len(a.no.list) > 0 {
			o.fail("QNT508", "Cannot continue in expect")
		}
		o.each(a, func(w world) {
			after := w.after()
			if !truth(s.valueOf(args[1], after)) {
				value.Fail("QNT508", "The condition of expect is false")
			}
			// What follows starts from the same state.
			o.yes.add(world{cur: after.cur, next: after.cur})
		})
	case "fail":
		a := s.outcomesOf(args[0], w)
		return outcomes{yes: a.no, no: a.yes, wrong: a.wrong}
	default:
		o.condition(s.call(op, args, w), w)
	}
	return o
}

// after is the world in which the state is the one that the last actions made.
func (w world) after() world { return world{cur: w.next} }

// Value evaluates a condition in a state.
func (s *Spec) Value(condition int, state State) (v value.Value, err error) {
	var o outcomes
	o.try(func() { v = s.value(s.p.Conditions[condition].Expr, scope{}, world{cur: state}) })
	if len(o.wrong) > 0 {
		return nil, o.wrong[0]
	}
	return v, nil
}

// Next returns the states to which an action leads, and all mistakes on the way. For an initial action, the state is nil. What a state assigns is not
// checked: it can leave a variable out.
func (s *Spec) Next(condition int, state State) (next []State, err error) {
	s.tried, s.Forgot = 0, false
	o := s.outcomes(s.p.Conditions[condition].Expr, scope{}, world{cur: state})
	var normal worlds
	for _, w := range o.yes.list {
		to := State{}
		for name, v := range w.next {
			to[name] = value.Normal(v)
		}
		normal.add(world{next: to})
	}
	for _, w := range normal.list {
		next = append(next, w.next)
	}
	return next, o.err()
}

func (o *outcomes) err() error {
	var errs []error
	for _, e := range o.wrong {
		errs = append(errs, e)
	}
	return errors.Join(errs...)
}

// Results are what a test can give: true, false or the code of a mistake.
func (s *Spec) Results(condition int) map[string]bool {
	s.tried, s.Forgot = 0, false
	o := s.outcomes(s.p.Conditions[condition].Expr, scope{}, world{})
	out := map[string]bool{}
	if len(o.yes.list) > 0 {
		out["true"] = true
	}
	if len(o.no.list) > 0 {
		out["false"] = true
	}
	for _, e := range o.wrong {
		out[e.Code] = true
	}
	if s.Forgot {
		out["QNT502"] = true
	}
	return out
}

// Side evaluates the left side of a condition such as c == c. So it gives the value of an expression that is no Boolean.
func (s *Spec) Side(condition int, state State) (v value.Value, err error) {
	var o outcomes
	o.try(func() { v = value.Settle(s.value(s.p.Conditions[condition].Expr.Args[0], scope{}, world{cur: state})) })
	if len(o.wrong) > 0 {
		return nil, o.wrong[0]
	}
	return v, nil
}
