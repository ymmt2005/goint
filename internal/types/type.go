package types

import (
	"cmp"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// Type is a type. During the inference, a part that is not known yet is a variable, and it gets
// its value in place.
type Type struct {
	// Kind is one of those of package syntax. TypeName is only used for a type without a
	// definition, as in type T. rowType is what the variable of a row can stand for.
	Kind syntax.TypeKind
	// Args are the parts of a type. The last one of an OperType is the result.
	Args []*Type
	// Fields belong to a TupleType, a RecType, a SumType and a rowType, and are in the order of
	// their names. The names in a tuple are 0, 1 and so on.
	Fields []Field
	// Rest is a variable for more fields, or nil if there are no others.
	Rest *Type
	// Decl is what a TypeName stands for.
	Decl *syntax.Decl

	// alias is the definition that this type is written with, and aliasArgs what it is applied
	// to. They are for messages, and show that a sum type comes from a definition.
	alias     *syntax.Decl
	aliasArgs []*Type

	// ground is true if the type has no variables.
	ground bool

	// The others belong to a TypeVar.

	// name is empty for a variable that does not come from the source.
	name string
	// bound is the value, or nil.
	bound *Type
	// level is the number of definitions around the place where the variable belongs, or generic.
	level int
	// rigid is true while a definition is checked whose annotation has the variable. It
	// stands for any type there, so it cannot be a certain one.
	rigid bool
	// result is true if the variable is the type of what an operator gives, which cannot be an operator.
	result bool
	// order says which of two variables with a name is older.
	order int
}

// Field is a field of a record, an item of a tuple or a variant.
type Field struct {
	Name string
	Type *Type
}

const rowType syntax.TypeKind = "row"

// generic is the level of a variable that is another one in each use of the definition.
const generic = math.MaxInt

var (
	intType  = &Type{Kind: syntax.IntType, ground: true}
	boolType = &Type{Kind: syntax.BoolType, ground: true}
	strType  = &Type{Kind: syntax.StrType, ground: true}
)

// newType returns a type with parts.
func newType(kind syntax.TypeKind, args ...*Type) *Type {
	return &Type{Kind: kind, Args: args, ground: !slices.ContainsFunc(args, func(a *Type) bool { return !a.ground })}
}

// newRow returns a type with fields, in any order.
func newRow(kind syntax.TypeKind, fields []Field, rest *Type) *Type {
	slices.SortFunc(fields, func(a, b Field) int { return cmp.Compare(a.Name, b.Name) })
	ground := rest == nil && !slices.ContainsFunc(fields, func(f Field) bool { return !f.Type.ground })
	return &Type{Kind: kind, Fields: fields, Rest: rest, ground: ground}
}

func newTuple(items ...*Type) *Type {
	fields := make([]Field, len(items))
	for i, t := range items {
		fields[i] = Field{strconv.Itoa(i), t}
	}
	return newRow(syntax.TupleType, fields, nil)
}

// Value returns the type that a variable has, or the type itself. All fields that are known
// are in Fields.
func (t *Type) Value() *Type {
	for t.bound != nil {
		t = t.bound
	}
	for t.Rest != nil {
		rest := t.Rest
		for rest.bound != nil {
			rest = rest.bound
		}
		if rest.Kind == syntax.TypeVar {
			if t.Rest != rest {
				t.Rest = rest
			}
			break
		}
		t.Fields = merge(t.Fields, rest.Fields)
		t.Rest = rest.Rest
	}
	return t
}

// Same reports whether two types have the same values. They can be from different programs, and written with different names.
func Same(a, b *Type) bool {
	a, b = a.Value(), b.Value()
	if a.Kind != b.Kind || (a.Rest == nil) != (b.Rest == nil) || a.Kind == syntax.TypeName && a.Decl.Name != b.Decl.Name {
		return false
	}
	return slices.EqualFunc(a.Args, b.Args, Same) &&
		slices.EqualFunc(a.Fields, b.Fields, func(f, g Field) bool { return f.Name == g.Name && Same(f.Type, g.Type) })
}

// finish returns the value of a type whose parts have no variables with values.
func (t *Type) finish(seen map[*Type]bool) *Type {
	t = t.Value()
	if t.ground || seen[t] {
		return t
	}
	seen[t] = true
	for _, ts := range [][]*Type{t.Args, t.aliasArgs} {
		for i, a := range ts {
			ts[i] = a.finish(seen)
		}
	}
	for i, f := range t.Fields {
		t.Fields[i].Type = f.Type.finish(seen)
	}
	return t
}

// merge returns the fields of a and b. If both have a field, that of a counts.
func merge(a, b []Field) []Field {
	if len(b) == 0 {
		return a
	}
	out := slices.Concat(a, b)
	slices.SortStableFunc(out, func(a, b Field) int { return cmp.Compare(a.Name, b.Name) })
	return slices.CompactFunc(out, func(a, b Field) bool { return a.Name == b.Name })
}

// field returns the type of a field, or nil.
func (t *Type) field(name string) *Type {
	i, ok := slices.BinarySearchFunc(t.Fields, name, func(f Field, name string) int { return cmp.Compare(f.Name, name) })
	if !ok {
		return nil
	}
	return t.Fields[i].Type
}

func (t *Type) isUnit() bool {
	t = t.Value()
	return t.Kind == syntax.TupleType && len(t.Fields) == 0 && t.Rest == nil
}

// maxText is about how long a type can be in a message.
const maxText = 300

// Alias returns the name of the definition that the type is written with, or nothing.
func (t *Type) Alias() string {
	if t = t.Value(); t.alias != nil {
		return t.alias.Name
	}
	return ""
}

// String returns the type for a message. It has the names from the source.
func (t *Type) String() string {
	p := newPrinter()
	p.taken(t)
	return p.text(t)
}

// FullString prints a type for callers that need the entire type, including
// fields beyond the diagnostic length limit.
func (t *Type) FullString() string {
	p := newPrinter()
	p.full = true
	p.taken(t)
	return p.text(t)
}

// printer writes the types of a message.
type printer struct {
	strings.Builder
	names map[*Type]string
	used  map[string]bool
	seen  int
	full  bool
}

func newPrinter() *printer { return &printer{names: map[*Type]string{}, used: map[string]bool{}} }

func (p *printer) text(t *Type) string {
	p.Reset()
	p.write(t)
	return p.Builder.String()
}

// reserve finds the names in an argument of a message.
func (p *printer) reserve(arg any) {
	switch arg := arg.(type) {
	case *Type:
		p.seen = 0
		p.taken(arg)
	case *reason:
		for _, a := range arg.args {
			p.reserve(a)
		}
	}
}

func (p *printer) sprintf(format string, args []any) string {
	out := make([]any, len(args))
	for i, a := range args {
		switch a := a.(type) {
		case *Type:
			out[i] = p.text(a)
		case *reason:
			out[i] = p.sprintf(a.format, a.args)
		default:
			out[i] = a
		}
	}
	return fmt.Sprintf(format, out...)
}

// taken finds the names of the variables that come from the source.
func (p *printer) taken(t *Type) {
	t = t.Value()
	if p.seen++; t.ground || !p.full && p.seen > maxText {
		return
	}
	if t.Kind == syntax.TypeVar && t.name != "" && !p.used[t.name] {
		p.names[t] = t.name
		p.used[t.name] = true
	}
	if p.full && t.alias != nil {
		for _, a := range t.aliasArgs {
			p.taken(a)
		}
		return
	}
	for _, a := range t.Args {
		p.taken(a)
	}
	for _, f := range t.Fields {
		p.taken(f.Type)
	}
	if t.Rest != nil {
		p.taken(t.Rest)
	}
}

func (p *printer) variable(v *Type) string {
	if p.names[v] == "" {
		for i := 0; ; i++ {
			name := string(rune('a' + i%26))
			if i >= 26 {
				name += strconv.Itoa(i / 26)
			}
			if !p.used[name] {
				p.names[v] = name
				p.used[name] = true
				break
			}
		}
	}
	return p.names[v]
}

func (p *printer) list(ts []*Type) {
	for i, t := range ts {
		if i > 0 {
			p.WriteString(", ")
		}
		p.write(t)
	}
}

func (p *printer) write(t *Type) {
	if !p.full && p.Len() > maxText {
		p.WriteString("...")
		return
	}
	t = t.Value()
	if t.alias != nil {
		p.WriteString(t.alias.Name)
		if len(t.aliasArgs) > 0 {
			p.WriteString("[")
			p.list(t.aliasArgs)
			p.WriteString("]")
		}
		return
	}
	switch t.Kind {
	case syntax.TypeVar:
		p.WriteString(p.variable(t))
	case syntax.TypeName:
		p.WriteString(t.Decl.Name)
	case syntax.SetType, syntax.ListType:
		p.WriteString(map[syntax.TypeKind]string{syntax.SetType: "Set[", syntax.ListType: "List["}[t.Kind])
		p.list(t.Args)
		p.WriteString("]")
	case syntax.MapType:
		if k := t.Args[0].Value(); k.alias == nil && (k.Kind == syntax.MapType || k.Kind == syntax.OperType) {
			p.WriteString("(")
			p.write(k)
			p.WriteString(")")
		} else {
			p.write(k)
		}
		p.WriteString(" -> ")
		p.write(t.Args[1])
	case syntax.OperType:
		n := len(t.Args) - 1
		p.WriteString("(")
		p.list(t.Args[:n])
		p.WriteString(") => ")
		p.write(t.Args[n])
	case syntax.TupleType:
		p.WriteString("(")
		for i := range t.Fields {
			if i > 0 {
				p.WriteString(", ")
			}
			if f := t.field(strconv.Itoa(i)); f != nil {
				p.write(f)
			}
		}
		if t.Rest != nil {
			p.WriteString(", ...")
		}
		p.WriteString(")")
	case syntax.RecType, rowType:
		p.WriteString("{ ")
		for i, f := range t.Fields {
			if i > 0 {
				p.WriteString(", ")
			}
			p.WriteString(f.Name + ": ")
			p.write(f.Type)
		}
		if t.Rest != nil {
			p.WriteString(" | " + p.variable(t.Rest))
		}
		p.WriteString(" }")
	case syntax.SumType:
		for i, f := range t.Fields {
			if i > 0 {
				p.WriteString(" | ")
			}
			p.WriteString(f.Name)
			if !f.Type.isUnit() {
				p.WriteString("(")
				p.write(f.Type)
				p.WriteString(")")
			}
		}
		if t.Rest != nil {
			p.WriteString(" | ...")
		}
	default:
		p.WriteString(string(t.Kind))
	}
}
