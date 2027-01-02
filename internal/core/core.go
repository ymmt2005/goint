// Package core is the language that goint evaluates. Package lower translates a spec into it.
//
// It can express less than Quint, on purpose. A Value has no place for an assignment or a choice, so no invariant can have one, whatever way it takes through
// the definitions of a spec. No operator is a value: a definition with an operator or an action as its argument is written out where a spec calls it. A name is a pointer
// to what it means. So an evaluator needs no rules for these, and all evaluators agree on them.
package core

import (
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
	"github.com/ymmt2005/goint/internal/value"
)

// Program is what a command runs.
type Program struct {
	// Vars are the variables of the state. A state has their values in this order.
	Vars []*Var
	// Conditions are those of the program of package resolve.
	Conditions []*Func
	// Assumptions must be true.
	Assumptions []*Func
	// Refusals are the places of the conditions with a reason to refuse a call, also of those that no step reaches. An action that the program does not use has none.
	Refusals []syntax.Pos
	// Names are those of the definitions of modules that the program needs.
	Names []string
}

// Var is a variable of the state. Every instance of a module has its own.
type Var struct {
	Name  string
	Index int
	// Short is the name in a message about the source: with the names of the instances, but not those of the modules.
	Short string
	Type  *types.Type
}

// Local is a parameter, or a definition inside an expression. It belongs to one Func, and has one place there that sets it.
type Local struct {
	Name string
}

// Func is a definition of a module, and is evaluated with new locals each time. It has a Value, an Action, or both. The latter is for any{} and all{} of conditions: in the
// place of an action, each part is tried.
type Func struct {
	// Name is for messages.
	Name   string
	Params []*Local
	Value  Value
	Action Action
	Pos    syntax.Pos
	// Formula is there for a condition that is a temporal property, which has neither of the others.
	Formula Formula
}

// Value is an expression that has a value in a state. It never changes the state, and always gives the same.
type Value interface{ value() }

// Action is an expression that is possible or not, in one or more ways. If it is possible, it can assign to variables. Some go through several states, which only a test does:
// Then, Reps, Expect and Fail.
type Action interface{ action() }

type (
	// Lit is a literal.
	Lit struct{ Is value.Value }

	// Read is the value of a variable.
	Read struct {
		Var *Var
		Pos syntax.Pos
	}

	// Get is the value of a local.
	Get struct{ Local *Local }

	// Let sets a local.
	Let struct {
		Local *Local
		Is    Value
		When  When
		In    Value
	}

	// Call is a call of a Func with a Value.
	Call struct {
		Func *Func
		Args []Value
		Pos  syntax.Pos
	}

	// Op is a built-in operator that evaluates all its arguments, from left to right.
	Op struct {
		Name string
		Args []Value
		Pos  syntax.Pos
	}

	// Over is a built-in operator that calls another one, the function. It evaluates all other arguments first.
	Over struct {
		Name string
		Args []Value
		Func Lambda
		Pos  syntax.Pos
	}

	// Logic is and, or or implies. It stops when the result is known.
	Logic struct {
		Name string
		Args []Value
	}

	// If is if.
	If struct{ Cond, Then, Else Value }

	// Match is match.
	Match struct {
		Of    Value
		Cases []Case[Value]
		Pos   syntax.Pos
	}

	// Record is a record.
	Record struct {
		Names []string
		Args  []Value
		Pos   syntax.Pos
	}

	// Field is a field of a record.
	Field struct {
		Of   Value
		Name string
	}

	// With is a record with another value for a field.
	With struct {
		Of   Value
		Name string
		Is   Value
		Pos  syntax.Pos
	}

	// Named is a value or an action that was written out in place of a call. It is for a reader of a trace or a message.
	Named struct {
		Written
		In Value
	}
)

// Written is the call that something was written out for.
type Written struct {
	Name string
	Args []Arg
	Pos  syntax.Pos
	// Declared is true if this is the name of a definition with the qualifier action.
	Declared bool
	// Gets are the arguments that are themselves actions or operators.
	Gets []*Argument
}

// Argument is an argument that is an action or an operator. Each call that passes it on has the same one.
type Argument struct {
	// Name is that of the first parameter that stands for it.
	Name string
}

// Arg is an argument that is a value: a Get, or a Read of a variable.
type Arg struct {
	Name string
	Is   Value
}

// When says when a local is computed.
type When int

const (
	// Needed is when something needs it, and never if nothing does.
	Needed When = iota
	// Now is at once, also if nothing needs it.
	Now
	// Kept is like Needed, but something in a later state of a run may be the first to need it. The value is that of the state in which the run comes to the Let.
	Kept
)

// Lambda is the function of an Over.
type Lambda struct {
	Params []*Local
	Body   Value
}

// Case is a case of a match. The tag _ is for all others.
type Case[T any] struct {
	Tag   string
	Local *Local
	Body  T
}

type (
	// Guard is possible if a condition is true.
	Guard struct {
		Cond Value
		// Refuses is why the code must refuse a call if the condition is false, or empty if that cannot happen or the model leaves it out.
		Refuses string
		// Pos is there for a part of an all.
		Pos syntax.Pos
	}

	// Answer is an action with what the code must answer, as a value in the state before.
	Answer struct {
		Is  Value
		In  Action
		Pos syntax.Pos
	}

	// Assign sets the next value of a variable.
	Assign struct {
		Var *Var
		Is  Value
		Pos syntax.Pos
	}

	// All is possible if all its parts are, one after the other.
	All struct{ Parts []Action }

	// Any is possible in all ways of its parts.
	Any struct {
		Parts []Action
		Pos   syntax.Pos
	}

	// IfAction is if, with an action in it.
	IfAction struct {
		Cond       Value
		Then, Else Action
	}

	// MatchAction is match, with an action in it.
	MatchAction struct {
		Of    Value
		Cases []Case[Action]
		Pos   syntax.Pos
	}

	// LetAction is Let in front of an action.
	LetAction struct {
		Local *Local
		Is    Value
		When  When
		In    Action
	}

	// Pick is nondet: the local is an element of the set.
	Pick struct {
		Local *Local
		Type  *types.Type
		Of    Value
		In    Action
		Pos   syntax.Pos
	}

	// Do is a call of a Func with an Action. Name is that of the definition with the qualifier action that the source calls, or empty. It can be another name for the one of the function.
	Do struct {
		Func *Func
		Name string
		Args []Value
		Pos  syntax.Pos
	}

	// NamedAction is Named for an action.
	NamedAction struct {
		Written
		In Action
	}

	// UsedArgument is the use of a parameter that stands for an action.
	UsedArgument struct {
		Of *Argument
		In Action
	}

	// Then goes on in the state that the first action makes.
	Then struct {
		First, Second Action
		// Pos is the last action before the then, and SecondPos what follows.
		Pos, SecondPos syntax.Pos
	}

	// Reps repeats an action. The local is the number of the repetition, from 0.
	Reps struct {
		Times Value
		Local *Local
		Body  Action
		Pos   syntax.Pos
	}

	// Expect checks a condition in the state that the action makes.
	Expect struct {
		First Action
		Cond  Value
		// Pos and CondPos are the action and the condition.
		Pos, CondPos syntax.Pos
	}

	// Fail is possible if the action is not.
	Fail struct {
		Action Action
		Pos    syntax.Pos
	}
)

func (*Lit) value()    {}
func (*Read) value()   {}
func (*Get) value()    {}
func (*Let) value()    {}
func (*Call) value()   {}
func (*Op) value()     {}
func (*Over) value()   {}
func (*Logic) value()  {}
func (*If) value()     {}
func (*Match) value()  {}
func (*Record) value() {}
func (*Field) value()  {}
func (*With) value()   {}
func (*Named) value()  {}

func (*Guard) action()        {}
func (*Answer) action()       {}
func (*Assign) action()       {}
func (*All) action()          {}
func (*Any) action()          {}
func (*IfAction) action()     {}
func (*MatchAction) action()  {}
func (*LetAction) action()    {}
func (*Pick) action()         {}
func (*Do) action()           {}
func (*NamedAction) action()  {}
func (*UsedArgument) action() {}
func (*Then) action()         {}
func (*Reps) action()         {}
func (*Expect) action()       {}
func (*Fail) action()         {}
