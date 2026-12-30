// Package syntax reads Quint source files.
//
// The tree has the form that Quint calls its IR: operators such as + are calls of iadd, and
// a pattern such as val (a, b) = e becomes a definition for each name. So the packages after
// this one see few kinds of nodes, and each node still knows its place in the source.
package syntax

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// File is a source file.
type File struct {
	Path string
	// Src is the text of the file.
	Src     string
	Modules []*Module
	// lines has the offset at which each line starts.
	lines []int
	// comments has the range of each comment.
	comments [][2]int
}

// Pos is a place in a file.
type Pos struct {
	File *File
	// Offset counts bytes from 0.
	Offset int
}

// Line returns the line and the column, which both start at 1. The column counts bytes.
func (p Pos) Line() (line, column int) {
	line = sort.SearchInts(p.File.lines, p.Offset+1)
	return line, p.Offset - p.File.lines[line-1] + 1
}

func (p Pos) String() string {
	if p.File == nil {
		return "-"
	}
	line, column := p.Line()
	return fmt.Sprintf("%s:%d:%d", p.File.Path, line, column)
}

// Span is the part of a file that a node comes from. End is after its last byte.
type Span struct {
	Pos Pos
	End int
}

// Module is a module.
type Module struct {
	Span
	Name  string
	Doc   string
	Decls []*Decl
}

// DeclKind is a kind of declaration.
type DeclKind string

const (
	Const    DeclKind = "const"
	Var      DeclKind = "var"
	Assume   DeclKind = "assume"
	OpDef    DeclKind = "def"
	TypeDef  DeclKind = "typedef"
	Import   DeclKind = "import"
	Export   DeclKind = "export"
	Instance DeclKind = "instance"
)

// Decl is a declaration in a module, or a definition inside an expression.
type Decl struct {
	Span
	Kind DeclKind
	// Name is empty for an import, an export and an instance. A name with a space, such as
	// "pattern 1", is made up by the parser, and unique only in its file.
	Name string
	Doc  string
	// Qualifier of an OpDef is val, def, pureval, puredef, action, run, temporal, nondet,
	// invariant or observation.
	Qualifier string
	// Type is the annotation, or the right side of a TypeDef. It can be nil.
	Type *Type
	// TypeParams are the parameters of a TypeDef.
	TypeParams []string
	// Expr is a lambda if the definition has parameters.
	Expr *Expr

	// The others belong to an import, an export or an instance.

	// Module is the name of the module.
	Module string
	// Member is the name after the dot, * for all names, or empty.
	Member string
	// As is the prefix for the names, or empty.
	As string
	// From is the file, as in the source, or empty.
	From string
	// Overrides are the constants that an instance sets.
	Overrides []Override
}

// Override gives a value to a constant.
type Override struct {
	Span
	Name string
	Expr *Expr
}

// ExprKind is a kind of expression.
type ExprKind string

const (
	Name   ExprKind = "name"
	Bool   ExprKind = "bool"
	Int    ExprKind = "int"
	Str    ExprKind = "str"
	App    ExprKind = "app"
	Lambda ExprKind = "lambda"
	Let    ExprKind = "let"
)

// Expr is an expression.
type Expr struct {
	Span
	Kind ExprKind
	// Name is the name, the text of a Str, or the operator of an App.
	Name string
	Bool bool
	Int  *big.Int
	Args []*Expr
	// Params and Qualifier belong to a Lambda. The qualifier is that of the definition, or
	// def.
	Params    []Param
	Qualifier string
	// Def belongs to a Let. Body is the body of a Let or a Lambda.
	Def  *Decl
	Body *Expr
}

// Param is a parameter of a lambda.
type Param struct {
	Span
	// Name can be _, or made up, such as "tuple 1". See Decl.
	Name string
	// Type can be nil.
	Type *Type
}

// TypeKind is a kind of type.
type TypeKind string

const (
	IntType   TypeKind = "int"
	BoolType  TypeKind = "bool"
	StrType   TypeKind = "str"
	TypeVar   TypeKind = "var"
	TypeName  TypeKind = "const"
	SetType   TypeKind = "set"
	ListType  TypeKind = "list"
	MapType   TypeKind = "fun"
	OperType  TypeKind = "oper"
	TupleType TypeKind = "tup"
	RecType   TypeKind = "rec"
	SumType   TypeKind = "sum"
	AppType   TypeKind = "app"
)

// Type is a type as the source has it.
type Type struct {
	Span
	Kind TypeKind
	// Name is the name of a TypeVar or a TypeName, and of what an AppType applies.
	Name string
	// Args are the parts of a type. The last one of an OperType is the result.
	Args []*Type
	// Fields belong to a RecType and a SumType.
	Fields []Field
	// Rest is the row variable of a RecType, or empty.
	Rest string
}

// Field is a field of a record type, or a variant of a sum type.
type Field struct {
	Name string
	Type *Type
	// Bare is a variant without a type, which is a value: with A | B(()), A is a value, and B
	// an operator that takes ().
	Bare bool
}

// String returns the type in the syntax of Quint.
func (t *Type) String() string {
	// Without this, fmt would recover from the fault. On Windows, even that can crash Go: https://go.dev/issue/81238
	if t == nil {
		return "<nil>"
	}
	list := func(ts []*Type) string {
		var out []string
		for _, a := range ts {
			out = append(out, a.String())
		}
		return strings.Join(out, ", ")
	}
	switch t.Kind {
	case TypeVar, TypeName:
		return t.Name
	case SetType:
		return "Set[" + list(t.Args) + "]"
	case ListType:
		return "List[" + list(t.Args) + "]"
	case MapType:
		if k := t.Args[0].Kind; k == MapType || k == OperType {
			return "(" + t.Args[0].String() + ") -> " + t.Args[1].String()
		}
		return t.Args[0].String() + " -> " + t.Args[1].String()
	case OperType:
		n := len(t.Args) - 1
		return "(" + list(t.Args[:n]) + ") => " + t.Args[n].String()
	case TupleType:
		return "(" + list(t.Args) + ")"
	case AppType:
		return t.Name + "[" + list(t.Args) + "]"
	case RecType, SumType:
		var out []string
		for _, f := range t.Fields {
			switch {
			case t.Kind == RecType:
				out = append(out, f.Name+": "+f.Type.String())
			case f.Bare:
				out = append(out, f.Name)
			default:
				out = append(out, f.Name+"("+f.Type.String()+")")
			}
		}
		if t.Kind == SumType {
			return strings.Join(out, " | ")
		}
		if t.Rest != "" {
			return "{ " + strings.Join(out, ", ") + " | " + t.Rest + " }"
		}
		return "{ " + strings.Join(out, ", ") + " }"
	default:
		return string(t.Kind)
	}
}

// Error is a mistake in the source. Code is the one that Quint has for it.
type Error struct {
	Span
	Code string
	Msg  string
}

func (e *Error) Error() string { return fmt.Sprintf("%v: [%s] %s", e.Pos, e.Code, e.Msg) }

// Errors are all mistakes that were found in a file.
type Errors []*Error

func (es Errors) Error() string {
	var out []string
	for _, e := range es {
		out = append(out, e.Error())
	}
	return strings.Join(out, "\n")
}
