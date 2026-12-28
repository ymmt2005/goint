package core

import "github.com/ymmt2005/goint/internal/syntax"

// Formula is a temporal property, or a part of one. It is true or false at a place of a behavior, see docs/temporal.md. No Value has a formula in it, so nothing can evaluate one in a state.
//
// The definitions that a property uses are written out, since a name in one stands for its expression at each place. What is left are functions that are evaluated in a state or for a step. Their
// parameters are the locals of all Each around them, from the outside to the inside.
type Formula interface{ formula() }

type (
	// Holds is a condition on the state.
	Holds struct{ Cond *Func }

	// Step is a condition on the step to the next state, and on whether one of the variables changes. With Keep, it is true if nothing changes or the condition is true, and otherwise if something
	// changes and the condition is true.
	Step struct {
		Cond *Func
		Vars []*Var
		Keep bool
	}

	// Not is not.
	Not struct{ Of Formula }

	// Join is an and, or an or.
	Join struct {
		Or    bool
		Parts []Formula
	}

	// Always is always.
	Always struct{ Of Formula }

	// Eventually is eventually.
	Eventually struct{ Of Formula }

	// Each is forall, or exists with Some. The set is the same in all states.
	Each struct {
		Of   *Func
		Some bool
		In   Formula
	}

	// Fair is weakFair, or strongFair with Strong. The function has an action that sets all of the variables.
	Fair struct {
		Action *Func
		Vars   []*Var
		Strong bool
	}
)

func (*Holds) formula()      {}
func (*Step) formula()       {}
func (*Not) formula()        {}
func (*Join) formula()       {}
func (*Always) formula()     {}
func (*Eventually) formula() {}
func (*Each) formula()       {}
func (*Fair) formula()       {}

// Walk calls visit for a formula and all in it, each of them once: an iff has its parts twice.
func Walk(f Formula, visit func(Formula)) { walk(f, visit, map[Formula]bool{}) }

func walk(f Formula, visit func(Formula), seen map[Formula]bool) {
	if seen[f] {
		return
	}
	seen[f] = true
	visit(f)
	switch f := f.(type) {
	case *Not:
		walk(f.Of, visit, seen)
	case *Join:
		for _, p := range f.Parts {
			walk(p, visit, seen)
		}
	case *Always:
		walk(f.Of, visit, seen)
	case *Eventually:
		walk(f.Of, visit, seen)
	case *Each:
		walk(f.In, visit, seen)
	}
}

// These values are only in the functions of a formula.
type (
	// Next is the value of an expression in the next state. It is only in the condition of a Step.
	Next struct{ In Value }

	// Enabled is true if an action is possible in the state.
	Enabled struct {
		Action Action
		Pos    syntax.Pos
	}
)

func (*Next) value()    {}
func (*Enabled) value() {}
