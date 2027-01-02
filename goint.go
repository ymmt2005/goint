// Package goint checks Quint specifications from Go.
//
// [Load] compiles a module with the properties listed in [Spec]. Use
// [Model.Check] to search reachable states, [Model.Simulate] to sample
// runs, or [Model.Next] to explore one step at a time. [Model.Outline]
// describes the module's declarations and possible actions.
//
// The library returns results and diagnostics to the caller. It writes
// no files or terminal output and starts no external programs.
//
// [State.Value] and [Named.Value] return JSON in the [Informal Trace Format].
//
// [Informal Trace Format]: https://apalache-mc.org/docs/adr/015adr-trace.html
package goint

import (
	"cmp"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"slices"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/itf"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// Spec selects a Quint module, its actions and the properties to check.
type Spec struct {
	// File is the path of a .qnt file.
	File string
	// Module is the name of a module in it. It can be empty if there is only one, or if it has the name of the file.
	Module string
	// Init and Step are the initial action and the step, as expressions. If they are empty, they are init and step.
	Init, Step string
	// Invariants must hold in every state. Observations are expressions
	// to reach in at least one state. Only the expressions listed here
	// are checked. Use [Model.Outline] to discover named properties.
	Invariants, Observations []string
	// Temporal lists temporal properties for [Model.Check].
	Temporal []string
	// ReadFile reads File and its imports. It defaults to [os.ReadFile].
	ReadFile func(path string) ([]byte, error)
}

// Model is a compiled module. Its methods are safe for concurrent use.
type Model struct {
	resolved *resolve.Program
	main     *resolve.Module
	program  *core.Program
	// explained notes what a step does.
	explained *exec.Model
	// properties follows the compiler's order after init and step:
	// invariants, observations, then temporal properties.
	properties                         []string
	invariants, observations, temporal []int
}

// Load compiles the actions and properties in s. Use [Typecheck] to check
// unused definitions too. Source diagnostics are returned as [Mistakes].
func Load(s Spec) (*Model, error) {
	p, err := s.resolve()
	if err != nil {
		return nil, err
	}
	main, err := p.Main(s.Module)
	if err != nil {
		return nil, mistakes(err)
	}
	actions := []string{cmp.Or(s.Init, "init"), cmp.Or(s.Step, "step")}
	program, err := compile.Temporal(p, main, actions, slices.Concat(s.Invariants, s.Observations), s.Temporal)
	if err != nil {
		return nil, mistakes(err)
	}
	m := &Model{resolved: p, main: main, program: program}
	number := func(texts []string) (out []int) {
		for _, t := range texts {
			m.properties = append(m.properties, t)
			out = append(out, check.Step+len(m.properties))
		}
		return out
	}
	m.invariants = number(s.Invariants)
	m.observations = number(s.Observations)
	m.temporal = number(s.Temporal)
	if m.explained, err = exec.New(program, exec.Options{Explain: true}); err != nil {
		return nil, mistakes(err)
	}
	return m, nil
}

// Typecheck checks names, types and effects in all modules, including unused
// definitions. It uses only File and ReadFile and returns [Mistakes] for
// source diagnostics.
func Typecheck(s Spec) error {
	p, err := s.resolve()
	if err != nil {
		return err
	}
	_, err = compile.Check(p)
	return mistakes(err)
}

func (s Spec) resolve() (*resolve.Program, error) {
	read := s.ReadFile
	if read == nil {
		read = os.ReadFile
	}
	p, err := resolve.LoadWith(s.File, read)
	return p, mistakes(err)
}

// texts returns the expressions of some conditions, in the order of the Spec.
func (m *Model) texts(conditions []int) []string {
	var out []string
	for _, c := range slices.Sorted(slices.Values(conditions)) {
		out = append(out, m.property(c))
	}
	return out
}

func (m *Model) property(condition int) string {
	if condition <= check.Step {
		return ""
	}
	return m.properties[condition-check.Step-1]
}

// Pos is a place in a file. Line and Column start at 1, and Offset at 0. Column and Offset count bytes.
type Pos struct {
	File                 string
	Line, Column, Offset int
}

func (p Pos) String() string {
	if p.File == "" {
		return "-"
	}
	return fmt.Sprintf("%s:%d:%d", p.File, p.Line, p.Column)
}

func posOf(p syntax.Pos) Pos {
	if p.File == nil {
		return Pos{}
	}
	line, column := p.Line()
	return Pos{File: p.File.Path, Line: line, Column: column, Offset: p.Offset}
}

// Mistake describes a diagnostic in a Quint specification.
type Mistake struct {
	// Pos is the zero value if the mistake is at no place in particular.
	Pos Pos
	// Code is that of Quint, such as QNT404. It can be empty.
	Code    string
	Message string
}

func (m *Mistake) Error() string {
	s := m.Message
	if m.Code != "" {
		s = "[" + m.Code + "] " + s
	}
	if m.Pos.File != "" {
		s = m.Pos.String() + ": " + s
	}
	return s
}

// Mistakes lists the diagnostics from [Load], [Typecheck] or [Model.Outline].
type Mistakes []*Mistake

func (ms Mistakes) Error() string {
	if len(ms) == 0 {
		return ""
	}
	return errors.Join(ms.Unwrap()...).Error()
}

// Unwrap lets errors.As find an individual [Mistake].
func (ms Mistakes) Unwrap() []error {
	errs := make([]error, len(ms))
	for i, m := range ms {
		errs[i] = m
	}
	return errs
}

// mistakes changes the type of an error if it is about the source.
func mistakes(err error) error {
	es, ok := errors.AsType[syntax.Errors](err)
	if !ok {
		return err
	}
	var out Mistakes
	for _, e := range es {
		out = append(out, &Mistake{Pos: posOf(e.Pos), Code: e.Code, Message: e.Msg})
	}
	return out
}

// mistake returns a mistake that shows only when the spec runs.
func mistake(err error) *Mistake {
	out := &Mistake{Message: err.Error()}
	if m, ok := errors.AsType[*exec.Mistake](err); ok {
		out.Pos = posOf(m.Pos)
	}
	if e, ok := errors.AsType[*value.Error](err); ok {
		out.Code, out.Message = e.Code, e.Message
	}
	return out
}

// State is a state of a model. It never changes.
type State struct {
	m      *Model
	values []value.Value
}

// Value returns the ITF JSON for a variable named in [Outline.Vars].
// It returns nil for an unknown or unset variable and an error for invalid UTF-8.
// Only [Model.Simulate] allows unset variables.
func (s *State) Value(variable string) (json.RawMessage, error) {
	for i, v := range s.m.program.Vars {
		if v.Name == variable && s.values[i] != nil {
			return itf.Value(s.values[i])
		}
	}
	return nil, nil
}

// Equal reports whether two states of the same model are the same.
func (s *State) Equal(t *State) bool {
	return t != nil && s.m == t.m && slices.EqualFunc(s.values, t.values, func(a, b value.Value) bool {
		return a == nil && b == nil || a != nil && b != nil && value.Equal(a, b)
	})
}

// Named describes an action argument or a nondeterministic choice.
type Named struct {
	Name string
	v    value.Value
}

// Value returns the ITF JSON for the value, or an error for invalid UTF-8.
func (n Named) Value() (json.RawMessage, error) { return itf.Value(n.v) }

// String returns the name and the value in the syntax of Quint.
func (n Named) String() string { return n.Name + " = " + n.v.String() }

// Step is what led to a state.
type Step struct {
	// Action is the unqualified name used by goint generate. It is empty
	// for an unnamed step. It usually matches Quint's mbt::actionTaken.
	Action string
	// Args are the arguments of Action that are values.
	Args []Named
	// Picks are all choices of nondet in the step, also those outside of Action, in their order.
	Picks []Named
}

func stepOf(events []exec.Event) Step {
	var s Step
	for _, e := range events {
		if e.Names {
			s.Action = exec.Declared(e.Name)
			for _, a := range e.Args {
				s.Args = append(s.Args, Named{Name: a.Name, v: a.Value})
			}
		}
		if e.Picked != nil {
			s.Picks = append(s.Picks, Named{Name: e.Name, v: e.Picked})
		}
	}
	return s
}

// Trace is a run of a model.
type Trace struct {
	States []*State
	// Steps[i] leads to States[i]. Steps[0] is the initial action.
	Steps []Step
	// Loop is the zero-based index of the state to revisit after the last
	// state, or nil for a finite trace.
	Loop *int
	// LoopStep describes the transition back to Loop. It is nil for a
	// finite trace or when the behavior stays put without taking a step.
	LoopStep *Step
}

func (m *Model) trace(t *check.Trace) *Trace {
	if t == nil {
		return nil
	}
	out := &Trace{}
	for i, s := range t.States {
		out.States = append(out.States, &State{m: m, values: s})
		var events []exec.Event
		if i < len(t.Steps) {
			events = t.Steps[i]
		}
		out.Steps = append(out.Steps, stepOf(events))
	}
	if t.Loop != nil {
		out.Loop = &t.Loop.Back
		if t.Loop.Step != nil {
			step := stepOf(t.Loop.Step)
			out.LoopStep = &step
		}
	}
	return out
}

// RunError is a mistake in a spec that shows only in a certain state, such as a read of a key that a map does not have.
type RunError struct {
	Mistake
	// Property is the expression that has the mistake, or empty if it is in the initial action or the step.
	Property string
	// Trace leads to the state. It has no states if the mistake is in the initial action.
	Trace *Trace
}

// Unwrap returns the Mistake.
func (e *RunError) Unwrap() error { return &e.Mistake }

func (m *Model) runError(err error) error {
	if e, ok := errors.AsType[*check.SpecError](err); ok {
		return m.specError(e)
	}
	return mistakes(err)
}

func (m *Model) specError(e *check.SpecError) *RunError {
	return &RunError{
		Mistake:  *mistake(e.Err),
		Property: m.property(e.Property),
		Trace:    cmp.Or(m.trace(e.Trace), &Trace{}),
	}
}
