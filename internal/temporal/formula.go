// Package temporal decides whether a temporal property holds for all behaviors of a graph. docs/temporal.md has the meaning, the method, and the proof that it is right.
//
// It knows nothing of Quint: a graph has states with numbers, and conditions with numbers that are true or false for a step.
package temporal

import (
	"fmt"
	"strings"
)

// Op is what a Formula is made of.
type Op int

const (
	// OpCond is a condition about a step.
	OpCond Op = iota
	OpNot
	// OpAnd without arguments is true, and OpOr without arguments is false.
	OpAnd
	OpOr
	OpAlways
	OpEventually
)

// Formula is true or false at each place of a behavior. Nothing changes one after it is made, so formulas can share parts.
type Formula struct {
	Op   Op
	Args []*Formula
	// Cond is the number of a condition.
	Cond int
}

// True and False are formulas, too.
var True, False = And(), Or()

func Cond(number int) *Formula       { return &Formula{Op: OpCond, Cond: number} }
func Not(p *Formula) *Formula        { return &Formula{Op: OpNot, Args: []*Formula{p}} }
func And(ps ...*Formula) *Formula    { return &Formula{Op: OpAnd, Args: ps} }
func Or(ps ...*Formula) *Formula     { return &Formula{Op: OpOr, Args: ps} }
func Implies(p, q *Formula) *Formula { return Or(Not(p), q) }
func Iff(p, q *Formula) *Formula     { return Or(And(p, q), And(Not(p), Not(q))) }

// IfElse is p where c is true, and q where it is not.
func IfElse(c, p, q *Formula) *Formula { return Or(And(c, p), And(Not(c), q)) }

func Always(p *Formula) *Formula     { return &Formula{Op: OpAlways, Args: []*Formula{p}} }
func Eventually(p *Formula) *Formula { return &Formula{Op: OpEventually, Args: []*Formula{p}} }
func LeadsTo(p, q *Formula) *Formula { return Always(Implies(p, Eventually(q))) }

// Infinitely says that p is true at infinitely many places.
func Infinitely(p *Formula) *Formula { return Always(Eventually(p)) }

// WeakFair and StrongFair say that a behavior is fair to an action. The conditions are whether the action can be taken in the state before a step, and whether the step takes it.
func WeakFair(can, takes *Formula) *Formula { return Infinitely(Or(Not(can), takes)) }
func StrongFair(can, takes *Formula) *Formula {
	return Implies(Infinitely(can), Infinitely(takes))
}

// String writes a formula in the way of Quint. Two formulas with the same text are the same.
func (f *Formula) String() string {
	// Without this, fmt would recover from the fault. On Windows, even that can crash Go: https://go.dev/issue/81238
	if f == nil {
		return "<nil>"
	}
	var args []string
	for _, a := range f.Args {
		args = append(args, a.String())
	}
	if f.Op == OpCond {
		return fmt.Sprintf("c%d", f.Cond)
	}
	return [...]string{OpNot: "not", OpAnd: "and", OpOr: "or", OpAlways: "always", OpEventually: "eventually"}[f.Op] + "(" + strings.Join(args, ", ") + ")"
}
