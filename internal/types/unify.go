package types

import (
	"fmt"
	"slices"
	"strconv"

	"github.com/ymmt2005/goint/internal/syntax"
)

// reason is why two types cannot be the same. The arguments are not in the text yet, so that a
// variable has one name in a whole message.
type reason struct {
	format string
	args   []any
	// plain is true if the types are not the same, and there is no more to say.
	plain bool
}

// noOperator is a rule of the manual. Quint only checks it for a lambda and for the name of an operator, but not for what a parameter gives.
const noOperator = "the result of an operator cannot be an operator"

func because(format string, args ...any) *reason { return &reason{format: format, args: args} }

// unify makes two types the same, by giving values to their variables. It returns why this is
// impossible, or nil. The reason says what is wrong with a, which is the type that something
// has, while b is the one that it must have.
func (c *checker) unify(a, b *Type) *reason {
	a, b = a.Value(), b.Value()
	switch {
	case a == b:
		return nil
	case a.Kind == syntax.TypeVar || b.Kind == syntax.TypeVar:
		return c.bind(a, b)
	case a.Kind != b.Kind || a.Decl != b.Decl:
		if a.Kind == syntax.TypeName && b.Kind == syntax.TypeName && a.Decl.Name == b.Decl.Name {
			return because("the type %s of %v is not that of %v", a, a.Decl.Pos, b.Decl.Pos)
		}
		return &reason{"%s is not %s", []any{a, b}, true}
	case a.Kind == syntax.TupleType || a.Kind == syntax.RecType || a.Kind == syntax.SumType:
		return c.unifyRows(a, b)
	case len(a.Args) != len(b.Args):
		return because("the operator has %s, not %d", count(len(a.Args)-1, "parameter"), len(b.Args)-1)
	}
	for i := range a.Args {
		if why := c.unify(a.Args[i], b.Args[i]); why != nil {
			return why
		}
	}
	return nil
}

// bind gives a value to one of two types. At least one of them is a variable.
func (c *checker) bind(a, b *Type) *reason {
	v, t := a, b
	if v.Kind != syntax.TypeVar || v.rigid && t.Kind == syntax.TypeVar && (!t.rigid || v.order < t.order) {
		// The older variable remains. It is rigid for longer, since a definition that starts later ends earlier.
		v, t = b, a
	}
	if t.Kind == syntax.TypeVar {
		t.level = min(t.level, v.level)
		t.result = t.result || v.result
	} else if v.rigid {
		return because("%s stands for any type, not for %s", v.name, t)
	} else if v.result && t.Kind == syntax.OperType {
		return because(noOperator)
	} else if !lower(t, v) {
		return because("%s would be a part of itself", v)
	}
	v.bound = t
	return nil
}

// lower prepares a type to be the value of a variable. Its variables cannot be more generic
// than that one. It returns false if the type contains the variable.
func lower(t, v *Type) bool {
	if t = t.Value(); t.ground {
		return true
	}
	if t.Kind == syntax.TypeVar {
		t.level = min(t.level, v.level)
		return t != v
	}
	return !slices.ContainsFunc(t.Args, func(a *Type) bool { return !lower(a, v) }) &&
		!slices.ContainsFunc(t.Fields, func(f Field) bool { return !lower(f.Type, v) }) &&
		(t.Rest == nil || lower(t.Rest, v))
}

func (c *checker) unifyRows(a, b *Type) *reason {
	var onlyA, onlyB []Field
	var both [][2]Field
	i, j := 0, 0
	for i < len(a.Fields) || j < len(b.Fields) {
		switch {
		case j == len(b.Fields) || i < len(a.Fields) && a.Fields[i].Name < b.Fields[j].Name:
			onlyA = append(onlyA, a.Fields[i])
			i++
		case i == len(a.Fields) || b.Fields[j].Name < a.Fields[i].Name:
			onlyB = append(onlyB, b.Fields[j])
			j++
		default:
			both = append(both, [2]Field{a.Fields[i], b.Fields[j]})
			i++
			j++
		}
	}
	if why := c.unifyRests(a, b, onlyA, onlyB); why != nil {
		return why
	}
	for _, f := range both {
		if why := c.unify(f[0].Type, f[1].Type); why != nil {
			return because("in %s, %s", part(a.Kind, f[0].Name), why)
		}
	}
	return nil
}

// unifyRests adds the fields that only one of two types has to the other one.
func (c *checker) unifyRests(a, b *Type, onlyA, onlyB []Field) *reason {
	switch {
	case len(onlyB) > 0 && (a.Rest == nil || a.Rest == b.Rest):
		return because("%s is missing in %s", part(a.Kind, onlyB[0].Name), a)
	case len(onlyA) > 0 && (b.Rest == nil || a.Rest == b.Rest):
		return because("%s is not in %s", part(a.Kind, onlyA[0].Name), b)
	case a.Rest == b.Rest:
		return nil
	case a.Rest != nil && b.Rest != nil && len(onlyA) == 0 && len(onlyB) == 0:
		return c.bind(a.Rest, b.Rest)
	}
	restA, restB := a.Rest, b.Rest
	if restA != nil && restB != nil && len(onlyA) > 0 && len(onlyB) > 0 {
		rest := c.fresh()
		restA, restB = rest, rest
	}
	// Each side gets the fields that only the other one has.
	for _, s := range []struct {
		rest   *Type
		fields []Field
		tail   *Type
	}{{a.Rest, onlyB, restB}, {b.Rest, onlyA, restA}} {
		if s.rest == nil || len(s.fields) == 0 && s.tail != nil {
			continue
		}
		if why := c.bind(s.rest, newRow(rowType, s.fields, s.tail)); why != nil {
			return why
		}
	}
	return nil
}

// part names a field for a message.
func part(kind syntax.TypeKind, name string) string {
	switch kind {
	case syntax.TupleType:
		n, _ := strconv.Atoi(name)
		return fmt.Sprintf("item %d", n+1)
	case syntax.SumType:
		return "variant " + name
	}
	return "field " + name
}

func count(n int, what string) string {
	if n != 1 {
		what += "s"
	}
	return fmt.Sprintf("%d %s", n, what)
}

// instantiate returns a type with new variables for its generic ones.
func (c *checker) instantiate(t *Type) *Type {
	return replace(t, map[*Type]*Type{}, func(v *Type) *Type {
		if v.level != generic {
			return v
		}
		n := c.fresh()
		n.result = v.result
		return n
	})
}

// replace returns a type with other variables. It keeps the parts that do not change.
func replace(t *Type, known map[*Type]*Type, other func(*Type) *Type) *Type {
	if t = t.Value(); t.ground {
		return t
	}
	if t.Kind == syntax.TypeVar {
		if known[t] == nil {
			known[t] = other(t)
		}
		return known[t]
	}
	out := *t
	changed := false
	all := func(ts []*Type) []*Type {
		var news []*Type
		for i, a := range ts {
			if n := replace(a, known, other); n != a.Value() {
				if news == nil {
					news = slices.Clone(ts)
				}
				news[i] = n
			}
		}
		if news == nil {
			return ts
		}
		changed = true
		return news
	}
	out.Args = all(t.Args)
	out.aliasArgs = all(t.aliasArgs)
	for i, f := range t.Fields {
		if n := replace(f.Type, known, other); n != f.Type.Value() {
			if &out.Fields[0] == &t.Fields[0] {
				out.Fields = slices.Clone(t.Fields)
			}
			out.Fields[i].Type = n
			changed = true
		}
	}
	if t.Rest != nil {
		out.Rest = replace(t.Rest, known, other)
		changed = changed || out.Rest != t.Rest
	}
	if !changed {
		return t
	}
	return &out
}

// clone returns a type with variables of its own, to try something with it.
func clone(t *Type) *Type {
	return replace(t, map[*Type]*Type{}, func(v *Type) *Type {
		n := *v
		return &n
	})
}

// generalize makes the variables generic that belong to no definition around this place.
func (c *checker) generalize(t *Type) {
	replace(t, map[*Type]*Type{}, func(v *Type) *Type {
		if v.level > c.level {
			v.level = generic
		}
		return v
	})
}
