package exec

import (
	"errors"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/value"
)

// A worker evaluates the parts of a temporal property like this: At goes to a state, and Toward to a step from there. Then the parts are true or false for these. The locals of a part are the elements
// that the quantifiers around it chose.

// At goes on to a state.
func (w *Worker) At(s State) {
	w.begin(s)
	w.after = nil
}

// Toward goes on to a step from the current state. The other values of the current state stay as they are.
func (w *Worker) Toward(s State) {
	w.states++
	w.after, w.afterAt = s, w.states
}

// part runs a function of a formula.
func (w *Worker) part(p *core.Func, locals []value.Value, run func(fn *function, f frame)) error {
	return w.safely(func() {
		fn := w.m.compiler.functions[p]
		f := w.push(fn.slots)
		for i, v := range locals {
			f[fn.params[i]] = v
		}
		run(fn, f)
	})
}

// True evaluates a condition. It is about the current state, or also about the next one.
func (w *Worker) True(p *core.Func, locals []value.Value) (is bool, err error) {
	err = w.part(p, locals, func(fn *function, f frame) { is = truth(fn.value.run(w, f)) })
	return is, err
}

// Elements returns the elements of the set of a quantifier. It gives up with a mistake if there are more than most.
func (w *Worker) Elements(p *core.Func, locals []value.Value, most int) (all []value.Value, err error) {
	w.At(nil)
	err = w.part(p, locals, func(fn *function, f frame) {
		if w.m.Explain {
			// The set itself can be fine, and still have too many elements.
			defer w.locate(p.Pos)
		}
		for v := range fn.value.reads.all() {
			value.Fail("QNT200", "The set of a quantifier in a temporal property must be the same in all states, but this one reads %s", w.m.Vars[v])
		}
		for v := range fn.value.run(w, f).(value.Set).All() {
			w.poll()
			if len(all) == most {
				value.Fail("QNT501", "A quantifier in a temporal property has more than %d elements, which is too much for goint", most)
			}
			all = append(all, value.Normal(v))
		}
	})
	return all, err
}

// Ways calls yield for each way to take the action of a fairness condition in the current state, if it changes one of the variables. A variable that the action leaves open is nil. yield must copy its
// argument to keep it, and must not use the worker.
func (w *Worker) Ways(p *core.Fair, locals []value.Value, yield func(State)) error {
	return w.part(p.Action, locals, func(fn *function, f frame) {
		w.returns = append(w.returns, back{next: func(w *Worker, _ frame) {
			changes := false
			for _, v := range p.Vars {
				switch to := w.next[v.Index]; {
				case to == nil:
					panic("goint: the action of a fairness condition leaves " + v.Name + " open")
				case !value.Equal(to, w.cur[v.Index]):
					changes = true
				}
			}
			if changes {
				yield(w.next)
			}
		}})
		fn.search.run(w, f)
	})
}

// errPossible ends the search for a way to take an action.
var errPossible = errors.New("possible")

// possible reports whether an action has a way at all. The action must end with errPossible.
func (w *Worker) possible(run step, f frame) (yes bool) {
	next, sp, returns, active, notes := w.next, w.sp, len(w.returns), w.active, len(w.notes)
	w.next = make(State, len(next))
	defer func() {
		if r := recover(); r == any(errPossible) {
			yes = true
		} else if r != nil {
			panic(r)
		}
		w.next, w.sp, w.returns, w.active, w.notes = next, sp, w.returns[:returns], active, w.notes[:notes]
	}()
	run(w, f)
	return false
}

func (c *compiler) enabled(fn *function, v *core.Enabled) (out code) {
	a := c.act(fn, v.Action, func(*Worker, frame) { panic(errPossible) })
	out.info = a.info
	out.partial = true
	out.weight = min(out.weight+1, maxWeight)
	out.run = func(w *Worker, f frame) value.Value { return value.Bool(w.possible(a.run, f)) }
	return out
}

// next evaluates a value in the next state.
func (c *compiler) next(fn *function, v *core.Next) (out code) {
	in := c.value(fn, v.In)
	out.info = in.info
	out.partial, out.steps = true, true
	out.run = func(w *Worker, f frame) value.Value {
		cur, at := w.cur, w.at
		w.cur, w.at = w.after, w.afterAt
		x := in.run(w, f)
		w.cur, w.at = cur, at
		return x
	}
	return out
}

// formula compiles the parts of a temporal property.
func (c *compiler) formula(f core.Formula) {
	core.Walk(f, func(f core.Formula) {
		switch f := f.(type) {
		case *core.Holds:
			c.function(f.Cond)
		case *core.Step:
			c.function(f.Cond)
		case *core.Each:
			c.function(f.Of)
		case *core.Fair:
			c.searcher(c.function(f.Action))
		}
	})
}

// Part runs something that evaluates parts of a temporal property, and returns the mistake that it runs into, or nil.
func (x *Explainer) Part(run func(w *Worker) error) error {
	x.w.notes = x.w.notes[:0]
	x.w.path = nil
	err := run(x.w)
	if m := (*Mistake)(nil); errors.As(err, &m) {
		// An action that a property asks about is none that happens.
		m.Done = nil
	}
	return err
}
