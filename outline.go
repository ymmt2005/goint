package goint

import (
	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// Outline describes the declarations and possible actions of a module.
type Outline struct {
	Module string
	// Vars includes imported state variables. Instance names qualify variables, as in a::n.
	Vars []Variable
	// Definitions lists visible operators in source order, including imports.
	Definitions []Definition
	// Types are the types that the module declares itself.
	Types []Definition
	// Actions lists possible steps in source order, including unreachable
	// branches. An action can occur several times with different choices.
	Actions []Action
}

// Variable describes a state variable or a nondeterministic choice.
type Variable struct {
	Name string
	Type *Type
}

// Definition describes a named declaration and its source location.
type Definition struct {
	Name string
	// Qualifier is as in the source, such as val, pure def, action or invariant. That of a type is type.
	Qualifier string
	Type      *Type
	// Doc is the text of the comment in front of it.
	Doc string
	// Pos is where it starts, and End the offset after its last byte.
	Pos Pos
	End int
}

// Action describes one possible path through the step expression.
type Action struct {
	// Name is that of Step.Action. It is empty for a step that takes no action with a name.
	Name string
	// Picks are the choices of nondet, as in Step.Picks.
	Picks []Variable
	// Guarded reports whether a condition might prevent the action.
	// Even an unguarded action needs a nonempty set for each pick.
	Guarded bool
}

// Outline inspects the module without running it. It also checks unused
// definitions and may return [Mistakes] that [Load] did not encounter.
func (m *Model) Outline() (*Outline, error) {
	info, err := compile.Check(m.resolved)
	if err != nil {
		return nil, mistakes(err)
	}
	out := &Outline{Module: m.main.Name}
	cache := make(typeCache)
	for _, v := range m.program.Vars {
		out.Vars = append(out.Vars, Variable{Name: v.Name, Type: cache.convert(v.Type)})
	}
	for _, o := range m.main.Operators() {
		d := o.Decl
		out.Definitions = append(out.Definitions, Definition{
			Name: o.Name, Qualifier: resolve.Qualifier(d.Qualifier), Type: cache.convert(info.Decls[d]),
			Doc: d.Doc, Pos: posOf(d.Pos), End: d.End,
		})
	}
	for _, d := range m.main.Decls {
		if d.Kind == syntax.TypeDef {
			out.Types = append(out.Types, Definition{
				Name: d.Name, Qualifier: "type", Type: cache.convert(info.Decls[d]),
				Doc: d.Doc, Pos: posOf(d.Pos), End: d.End,
			})
		}
	}
	ways, err := exec.Ways(m.program.Conditions[check.Step])
	if err != nil {
		return nil, err
	}
	for _, w := range ways {
		a := Action{Name: w.Action, Guarded: w.Guarded}
		for _, p := range w.Picks {
			a.Picks = append(a.Picks, Variable{Name: p.Local.Name, Type: cache.convert(p.Type)})
		}
		out.Actions = append(out.Actions, a)
	}
	return out, nil
}

// Values of Type.Kind.
const (
	IntType   = string(syntax.IntType)
	BoolType  = string(syntax.BoolType)
	StrType   = string(syntax.StrType)
	TypeVar   = string(syntax.TypeVar)
	TypeName  = string(syntax.TypeName)
	SetType   = string(syntax.SetType)
	ListType  = string(syntax.ListType)
	MapType   = string(syntax.MapType)
	OperType  = string(syntax.OperType)
	TupleType = string(syntax.TupleType)
	RecType   = string(syntax.RecType)
	SumType   = string(syntax.SumType)
)

// Type describes a Quint type. Treat it as read-only. An outline can share
// the same type between several declarations or fields.
type Type struct {
	// Kind identifies the type, for example [IntType], [MapType] or [TypeVar].
	Kind string
	// Name is that of the definition that the type is written with, or empty.
	Name string
	// Args are the elements of a set or list, the keys and values of a map, or the parameters and the result of an operator.
	Args []*Type
	// Fields are those of a record or tuple, or the variants of a sum type, in the order of their names. Those of a tuple are 0, 1 and so on.
	Fields []Variable

	source *types.Type
}

// String returns the type in the syntax of Quint.
func (t *Type) String() string {
	if t.source == nil {
		return t.Kind
	}
	return t.source.FullString()
}

// Preserve sharing between nested aliases without sharing mutable results
// between calls to Outline.
type typeCache map[*types.Type]*Type

func (cache typeCache) convert(t *types.Type) *Type {
	if t == nil {
		return nil
	}
	t = t.Value()
	if known := cache[t]; known != nil {
		return known
	}
	out := &Type{Kind: string(t.Kind), Name: t.Alias(), source: t}
	cache[t] = out
	if t.Kind == syntax.TypeName && t.Decl != nil {
		out.Name = t.Decl.Name
	}
	for _, a := range t.Args {
		out.Args = append(out.Args, cache.convert(a))
	}
	for _, f := range t.Fields {
		out.Fields = append(out.Fields, Variable{Name: f.Name, Type: cache.convert(f.Type)})
	}
	return out
}
