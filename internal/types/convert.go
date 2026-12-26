package types

import (
	"cmp"
	"slices"

	"github.com/ymmt2005/goint/internal/syntax"
)

// scope has the names of type variables. A name can stand for a type, and also for the rest of
// a row.
type scope struct {
	parent *scope
	names  map[string]*variable
	// rigid is true for an annotation of an operator, which has to work for any type.
	rigid bool
}

type variable struct{ typ, row *Type }

func (s *scope) lookup(name string) *variable {
	for at := s; at != nil; at = at.parent {
		if v := at.names[name]; v != nil {
			return v
		}
	}
	return nil
}

// variable returns what a name stands for. A name that is not known is a new variable.
func (c *checker) variable(name string, s *scope) *variable {
	v := s.lookup(name)
	if v == nil {
		named := func() *Type {
			t := c.fresh()
			c.order++
			t.name, t.rigid, t.order = name, s.rigid, c.order
			return t
		}
		v = &variable{named(), named()}
		if s.names == nil {
			s.names = map[string]*variable{}
		}
		s.names[name] = v
	}
	return v
}

// end makes the variables of a scope like any others.
func (s *scope) end() {
	for _, v := range s.names {
		v.typ.rigid, v.row.rigid = false, false
	}
}

// convert returns the type that the source has.
func (c *checker) convert(t *syntax.Type, s *scope) *Type {
	var args []*Type
	if t.Kind != syntax.AppType {
		for _, a := range t.Args {
			args = append(args, c.convert(a, s))
		}
	}
	switch t.Kind {
	case syntax.IntType:
		return intType
	case syntax.BoolType:
		return boolType
	case syntax.StrType:
		return strType
	case syntax.TypeVar:
		return c.variable(t.Name, s).typ
	case syntax.TypeName:
		return c.named(t, nil)
	case syntax.AppType:
		var vars []*variable
		for _, a := range t.Args {
			vars = append(vars, c.argument(a, s))
		}
		return c.named(t, vars)
	case syntax.TupleType:
		return newTuple(args...)
	case syntax.RecType, syntax.SumType:
		var fields []Field
		for _, f := range t.Fields {
			fields = append(fields, Field{f.Name, c.convert(f.Type, s)})
		}
		var rest *Type
		if t.Rest != "" {
			rest = c.variable(t.Rest, s).row
			// With type F[r] = { x: int | r }, the argument of F can have a field x too.
			fields = append(fields, rest.Value().Fields...)
		}
		slices.SortStableFunc(fields, func(a, b Field) int { return cmp.Compare(a.Name, b.Name) })
		for i, f := range fields[min(1, len(fields)):] {
			if old := fields[i]; f.Name == old.Name {
				if why := c.unify(f.Type, old.Type); why != nil {
					c.fail(t.Span, "%s is there twice, with other types: %s", part(t.Kind, f.Name), why)
				}
			}
		}
		fields = slices.CompactFunc(fields, func(a, b Field) bool { return a.Name == b.Name })
		if rest != nil {
			rest = rest.Value()
			if rest.Kind == rowType {
				rest = rest.Rest
			}
		}
		return newRow(t.Kind, fields, rest)
	}
	return newType(t.Kind, args...)
}

// argument returns what the parameter of a type stands for. After the bar in
// type F[r] = { x: int | r }, a record stands for its fields.
func (c *checker) argument(t *syntax.Type, s *scope) *variable {
	if t.Kind == syntax.TypeVar {
		return c.variable(t.Name, s)
	}
	typ := c.convert(t, s)
	v := typ.Value()
	if v.Kind == syntax.RecType || v.Kind == syntax.TupleType {
		return &variable{typ, newBound(newRow(rowType, slices.Clone(v.Fields), v.Rest))}
	}
	// Quint takes a type without fields for a record that is not known.
	return &variable{typ, c.fresh()}
}

func newBound(t *Type) *Type { return &Type{Kind: syntax.TypeVar, bound: t, ground: t.ground} }

// named returns the type with a name, applied to arguments.
func (c *checker) named(t *syntax.Type, args []*variable) *Type {
	d := c.p.Types[t].Decl
	if len(args) != len(d.TypeParams) {
		c.fail(t.Span, "the type %s has %s, not %d", d.Name, count(len(d.TypeParams), "parameter"), len(args))
	}
	if len(args) == 0 {
		return c.alias(d)
	}
	s := &scope{names: map[string]*variable{}}
	var typs []*Type
	for i, p := range d.TypeParams {
		s.names[p] = args[i]
		typs = append(typs, args[i].typ)
	}
	return withAlias(c.convert(d.Type, s), d, typs)
}

// alias returns the type of a definition without parameters. It is always the same pointer, so
// two such types are quick to compare.
func (c *checker) alias(d *syntax.Decl) *Type {
	t, ok := c.aliases[d]
	if ok && t == nil {
		// The definition is wrong, which is a mistake for itself.
		return c.fresh()
	}
	if ok {
		return t
	}
	if d.Type == nil {
		t = &Type{Kind: syntax.TypeName, Decl: d, ground: true}
	} else if !c.guard(func() { t = withAlias(c.convert(d.Type, &scope{}), d, nil) }) {
		c.aliases[d] = nil
		return c.fresh()
	}
	if t.ground {
		// Otherwise it has a row that is not known, which can differ in each use.
		c.aliases[d] = t
	}
	return t
}

func withAlias(t *Type, d *syntax.Decl, args []*Type) *Type {
	if t = t.Value(); t.Kind == syntax.TypeVar {
		return t
	}
	out := *t
	out.alias, out.aliasArgs = d, args
	return &out
}

// fail ends the current declaration with an error.
func (c *checker) fail(at syntax.Span, format string, args ...any) {
	p := newPrinter()
	// The variables that have a name in the source keep it.
	for _, a := range args {
		p.reserve(a)
	}
	panic(&syntax.Error{Span: at, Code: "QNT000", Msg: p.sprintf(format, args)})
}

// guard runs a function up to the first mistake.
func (c *checker) guard(f func()) (ok bool) {
	defer func() {
		switch r := recover().(type) {
		case nil:
		case *syntax.Error:
			c.errs = append(c.errs, r)
			ok = false
		default:
			panic(r)
		}
	}()
	f()
	return true
}
