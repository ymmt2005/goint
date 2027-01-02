// Package types finds the type of every expression, and refuses a spec with mistakes in them.
//
// The rules are those of Quint. A definition can be used with many types if its own type has
// variables, while a parameter, a variable of the state and a constant have one type. A record,
// a tuple and a sum type can have fields that are not known, which another variable stands for.
//
// Variables get their values in place, and a level says to which definition each belongs, so
// it is clear which of them are open when a definition ends.
//
// There is one error for each declaration, at the smallest part that it is about.
package types

import (
	"slices"
	"strconv"

	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// Info has the types of a program.
type Info struct {
	Decls  map[*syntax.Decl]*Type
	Params map[*syntax.Param]*Type
	Exprs  map[*syntax.Expr]*Type
}

// Check finds the types of all modules and of the conditions, which must be Boolean. If the error is of the
// type syntax.Errors, the spec has mistakes.
func Check(p *resolve.Program) (*Info, error) {
	c := &checker{
		p:       p,
		info:    &Info{map[*syntax.Decl]*Type{}, map[*syntax.Param]*Type{}, map[*syntax.Expr]*Type{}},
		aliases: map[*syntax.Decl]*Type{},
		state:   map[*syntax.Decl]*scope{},
	}
	for _, m := range p.Modules {
		all := &scope{}
		for _, d := range m.Decls {
			if d.Kind == syntax.Var || d.Kind == syntax.Const {
				c.state[d] = all
			}
		}
	}
	for _, m := range p.Modules {
		for _, d := range m.Decls {
			c.decl(d)
		}
	}
	for _, e := range p.Conditions {
		c.condition(e.Expr)
	}
	if len(c.errs) > 0 {
		return nil, p.SortErrors(c.errs)
	}
	c.info.finish()
	return c.info, nil
}

// finish replaces the variables by their values, so that reading the types changes nothing.
func (info *Info) finish() {
	seen := map[*Type]bool{}
	for d, t := range info.Decls {
		info.Decls[d] = t.finish(seen)
	}
	for p, t := range info.Params {
		info.Params[p] = t.finish(seen)
	}
	for e, t := range info.Exprs {
		info.Exprs[e] = t.finish(seen)
	}
}

type checker struct {
	p       *resolve.Program
	info    *Info
	aliases map[*syntax.Decl]*Type
	// state has the names of type variables for each constant and variable. Those of a module share them.
	state map[*syntax.Decl]*scope
	errs  syntax.Errors
	// order is the number of type variables with a name so far.
	order int

	// level is the number of definitions around the current place.
	level int
	// names has the type variables that the current definition can use.
	names *scope
	// variants are the calls of the built-in operator variant in the current declaration.
	variants []variant
	allSums  []*syntax.Decl
}

// variant is a value of a sum type that is not known where the value is made.
type variant struct {
	at  syntax.Span
	typ *Type
}

func (c *checker) fresh() *Type { return &Type{Kind: syntax.TypeVar, level: c.level} }

func (c *checker) condition(e *syntax.Expr) {
	c.guard(func() {
		c.expect(e, boolType, "a condition")
		c.settle()
	})
	c.level, c.names, c.variants = 0, nil, nil
}

// decl checks a declaration of a module, and returns the type of what it defines.
func (c *checker) decl(d *syntax.Decl) *Type {
	if t := c.info.Decls[d]; t != nil {
		return t
	}
	level, names, variants := c.level, c.names, c.variants
	defer func() { c.level, c.names, c.variants = level, names, variants }()
	c.level, c.names, c.variants = 0, nil, nil

	var t *Type
	ok := c.guard(func() {
		switch d.Kind {
		case syntax.TypeDef:
			if len(d.TypeParams) == 0 {
				t = c.alias(d)
			} else {
				t = c.convert(d.Type, &scope{})
			}
		case syntax.Var, syntax.Const:
			t = c.convert(d.Type, c.state[d])
		case syntax.OpDef:
			t = c.def(d)
		case syntax.Assume:
			t = boolType
			c.expect(d.Expr, t, "an assumption")
			c.settle()
		case syntax.Instance:
			for i, o := range d.Overrides {
				if constant := c.p.Constant(d, i); constant != nil {
					c.expect(o.Expr, c.decl(constant), "the constant "+o.Name)
				}
			}
			c.settle()
		}
	})
	if !ok && t == nil {
		// It can be anything, so that there are no more errors where it is used.
		t = &Type{Kind: syntax.TypeVar, level: generic}
	}
	if t != nil {
		c.info.Decls[d] = t
	}
	return t
}

// def finds the type of a definition, in a module or in an expression.
func (c *checker) def(d *syntax.Decl) *Type {
	outer := c.names
	c.level++
	// The definitions inside this one know the variables in the types of its parameters, but
	// not those that are only in the type of its result.
	c.names = &scope{parent: outer, rigid: true}
	all := &scope{parent: outer, rigid: true}
	// This is also necessary after a mistake, since a constant can have such a variable in its type.
	// Those of c.names have the ones of all as their values.
	defer all.end()
	var t *Type
	if d.Type != nil {
		t = c.convert(d.Type, all)
		c.expect(d.Expr, t, d.Name)
	} else {
		t = c.expr(d.Expr, nil, d.Name)
	}
	if d.Qualifier == "invariant" || d.Qualifier == "observation" {
		c.require(d.Expr, t, boolType, "an "+d.Qualifier)
	}
	c.settle()
	c.names = outer
	c.level--
	c.generalize(t)
	return t
}

// settle finds the sum types of the variants in this definition.
func (c *checker) settle() {
	for _, v := range c.variants {
		if !slices.ContainsFunc(c.sums(), func(d *syntax.Decl) bool {
			// A type that does not match must leave no values behind.
			return c.unify(clone(v.typ), c.convert(d.Type, &scope{})) == nil &&
				c.unify(v.typ, c.convert(d.Type, &scope{})) == nil
		}) {
			c.fail(v.at, "no type has the variants of %s", v.typ)
		}
	}
	c.variants = nil
}

// sums returns the definitions of all sum types.
func (c *checker) sums() []*syntax.Decl {
	if c.allSums == nil {
		for _, m := range c.p.Modules {
			for _, d := range m.Decls {
				if d.Kind == syntax.TypeDef && d.Type != nil && d.Type.Kind == syntax.SumType {
					c.allSums = append(c.allSums, d)
				}
			}
		}
	}
	return c.allSums
}

// expect checks an expression that must have a type. who says what needs that.
func (c *checker) expect(e *syntax.Expr, want *Type, who string) {
	c.require(e, c.expr(e, want, who), want, who)
}

func (c *checker) require(e *syntax.Expr, got, want *Type, who string) {
	why := c.unify(got, want)
	if why == nil {
		return
	}
	format, args := "this has the type %s, but %s must have the type %s", []any{got, who, want}
	if !why.plain || why.args[0] != got.Value() {
		format, args = format+": %s", append(args, why)
	}
	c.fail(e.Span, format, args...)
}

// expr finds the type of an expression. want is the type that it must have, or nil. It only
// serves to put an error at a smaller part: the caller has to compare the types.
func (c *checker) expr(e *syntax.Expr, want *Type, who string) (t *Type) {
	defer func() { c.info.Exprs[e] = t }()
	switch e.Kind {
	case syntax.Bool:
		return boolType
	case syntax.Int:
		return intType
	case syntax.Str:
		return strType
	case syntax.Name:
		return c.name(e, 2)
	case syntax.Lambda:
		return c.lambda(e, want, who)
	case syntax.Let:
		c.info.Decls[e.Def] = c.def(e.Def)
		return c.expr(e.Body, want, who)
	}
	t = c.app(e, want)
	c.result(e, t)
	return t
}

// result makes sure that what an operator gives is no operator, also if its type is not known yet.
func (c *checker) result(e *syntax.Expr, t *Type) {
	switch t = t.Value(); t.Kind {
	case syntax.OperType:
		c.fail(e.Span, noOperator)
	case syntax.TypeVar:
		t.result = true
	}
}

// name returns the type of the name or the operator of an expression. n is the number of
// arguments.
func (c *checker) name(e *syntax.Expr, n int) *Type {
	ref := c.p.Refs[e]
	switch {
	case ref == nil:
		t := c.signature(e.Name, n)
		if t == nil {
			c.fail(e.Span, "the operator %s cannot stand here", e.Name)
		}
		return t
	case ref.Param != nil:
		return c.info.Params[ref.Param]
	case ref.Local():
		return c.instantiate(c.info.Decls[ref.Decl])
	}
	return c.instantiate(c.decl(ref.Decl))
}

func (c *checker) lambda(e *syntax.Expr, want *Type, who string) *Type {
	if want != nil {
		if want = want.Value(); want.Kind != syntax.OperType || len(want.Args) != len(e.Params)+1 {
			want = nil
		}
	}
	args := make([]*Type, len(e.Params)+1)
	for i := range e.Params {
		p := &e.Params[i]
		if want != nil {
			args[i] = want.Args[i]
		} else {
			args[i] = c.fresh()
		}
		if p.Type != nil {
			// The annotation of the definition has this type too. Here, the names in it become
			// known to the definitions inside.
			c.unify(c.convert(p.Type, c.names), args[i])
		}
		c.info.Params[p] = args[i]
	}
	last := len(e.Params)
	if want != nil {
		args[last] = want.Args[last]
		c.expect(e.Body, args[last], "the result of "+who)
	} else {
		args[last] = c.expr(e.Body, nil, "the result of "+who)
	}
	c.result(e.Body, args[last])
	return newType(syntax.OperType, args...)
}

func (c *checker) app(e *syntax.Expr, want *Type) *Type {
	if c.p.Refs[e] == nil {
		switch e.Name {
		case "Rec":
			return c.record(e)
		case "Tup":
			var items []*Type
			for _, a := range e.Args {
				items = append(items, c.expr(a, nil, ""))
			}
			return newTuple(items...)
		case "field", "with", "fieldNames", "item":
			return c.access(e)
		case "variant":
			c.arity(e, 2)
			label := c.label(e, 0)
			if want != nil {
				// In a constructor, the declaration says the type. Another one with the same variants
				// must have no effect on it.
				if w := want.Value(); w.Kind == syntax.SumType && w.alias != nil && w.field(label) != nil {
					c.expect(e.Args[1], w.field(label), "the variant "+label)
					return w
				}
			}
			t := newRow(syntax.SumType, []Field{{label, c.expr(e.Args[1], nil, "")}}, c.fresh())
			c.variants = append(c.variants, variant{e.Span, t})
			return t
		case "matchVariant":
			return c.match(e)
		}
	}
	name := syntax.Symbol(e.Name)
	t := c.name(e, len(e.Args)).Value()
	switch t.Kind {
	case syntax.TypeVar:
		// It is a parameter whose type is not known yet.
		var args []*Type
		for _, a := range e.Args {
			args = append(args, c.expr(a, nil, ""))
		}
		result := c.fresh()
		op := newType(syntax.OperType, append(args, result)...)
		if why := c.unify(t, op); why != nil {
			c.fail(e.Span, "%s cannot have the type %s: %s", name, op, why)
		}
		return result
	case syntax.OperType:
	default:
		c.fail(e.Span, "%s has the type %s, so it takes no arguments", name, t)
	}
	n := len(t.Args) - 1
	if len(e.Args) != n {
		c.fail(e.Span, "%s takes %s, not %d", name, count(n, "argument"), len(e.Args))
	}
	for i, a := range e.Args {
		c.expect(a, t.Args[i], argument(e, i))
	}
	return t.Args[n]
}

// argument says for a message what an argument is.
func argument(e *syntax.Expr, i int) string {
	switch {
	case e.Name == "ite":
		return []string{"the condition of if", "the first branch", "the else branch"}[i]
	case e.Name == "assign" && e.Args[0].Kind == syntax.Name:
		return "the next value of " + e.Args[0].Name
	}
	return "argument " + strconv.Itoa(i+1) + " of " + syntax.Symbol(e.Name)
}

func (c *checker) arity(e *syntax.Expr, n int) {
	if len(e.Args) != n {
		c.fail(e.Span, "%s takes %s, not %d", e.Name, count(n, "argument"), len(e.Args))
	}
}

// label returns an argument that must be a string in the source.
func (c *checker) label(e *syntax.Expr, i int) string {
	if e.Args[i].Kind != syntax.Str {
		c.fail(e.Args[i].Span, "argument %d of %s must be a string in quotes", i+1, e.Name)
	}
	c.info.Exprs[e.Args[i]] = strType
	return e.Args[i].Name
}

func (c *checker) record(e *syntax.Expr) *Type {
	if len(e.Args)%2 != 0 {
		c.fail(e.Span, "a field of Rec has no value")
	}
	var fields []Field
	for i := 0; i < len(e.Args); i += 2 {
		name := c.label(e, i)
		if slices.ContainsFunc(fields, func(f Field) bool { return f.Name == name }) {
			c.fail(e.Args[i].Span, "the field %s is there twice", name)
		}
		fields = append(fields, Field{name, c.expr(e.Args[i+1], nil, "")})
	}
	return newRow(syntax.RecType, fields, nil)
}

// maxItem is the largest item that can be taken from a tuple whose size is not known.
const maxItem = 1000

// access checks the operators that take a record or a tuple apart.
func (c *checker) access(e *syntax.Expr) *Type {
	kind, name, what := syntax.RecType, "", "record"
	switch e.Name {
	case "field":
		c.arity(e, 2)
		name = c.label(e, 1)
	case "with":
		c.arity(e, 3)
		name = c.label(e, 1)
	case "fieldNames":
		c.arity(e, 1)
	case "item":
		c.arity(e, 2)
		i := e.Args[1]
		if i.Kind != syntax.Int {
			c.fail(i.Span, "argument 2 of item must be a number, and not something to calculate")
		}
		if !i.Int.IsInt64() || i.Int.Int64() < 1 || i.Int.Int64() > maxItem {
			c.fail(i.Span, "no tuple has an item %s", i.Int)
		}
		c.info.Exprs[i] = intType
		kind, name, what = syntax.TupleType, strconv.Itoa(int(i.Int.Int64())-1), "tuple"
	}
	t := c.expr(e.Args[0], nil, "").Value()
	if t.Kind != kind {
		if t.Kind != syntax.TypeVar {
			c.fail(e.Args[0].Span, "this has the type %s, which is not a %s", t, what)
		}
		open := newRow(kind, nil, c.fresh())
		if why := c.unify(t, open); why != nil {
			c.fail(e.Args[0].Span, "this is not a %s: %s", what, why)
		}
		t = open
	}
	if e.Name == "fieldNames" {
		return newType(syntax.SetType, strType)
	}
	f := t.field(name)
	if f == nil {
		f = c.fresh()
		fields := []Field{{name, f}}
		if kind == syntax.TupleType {
			// It has all items before this one too.
			fields = nil
			for i := range int(e.Args[1].Int.Int64()) {
				fields = append(fields, Field{strconv.Itoa(i), c.fresh()})
			}
			f = fields[len(fields)-1].Type
		}
		// The missing field is the only possible mistake, or else the variable of an annotation.
		if t.Rest == nil {
			c.fail(e.Span, "%s has no %s", t, part(kind, name))
		}
		if why := c.unify(t, newRow(kind, fields, c.fresh())); why != nil {
			c.fail(e.Span, "%s", why)
		}
	}
	if e.Name == "with" {
		c.expect(e.Args[2], f, "the field "+name)
		return t
	}
	return f
}

// match checks matchVariant(value, label, operator, ...).
func (c *checker) match(e *syntax.Expr) *Type {
	if len(e.Args)%2 != 1 {
		c.fail(e.Span, "a case of matchVariant has no operator")
	}
	var fields []Field
	var ops []*Type
	var rest *Type
	result := c.fresh()
	for i := 1; i < len(e.Args); i += 2 {
		if rest != nil {
			c.fail(e.Args[i].Span, "the case _ must be the last one")
		}
		label := c.label(e, i)
		var t *Type
		if j := slices.IndexFunc(fields, func(f Field) bool { return f.Name == label }); j >= 0 {
			t = fields[j].Type
		} else {
			t = c.fresh()
			if label == "_" {
				rest = c.fresh()
			} else {
				fields = append(fields, Field{label, t})
			}
		}
		ops = append(ops, newType(syntax.OperType, t, result))
	}
	value := e.Args[0]
	got := c.expr(value, nil, "").Value()
	if got.Kind == syntax.SumType && got.Rest == nil {
		for i := 1; i < len(e.Args); i += 2 {
			if l := e.Args[i].Name; l != "_" && got.field(l) == nil {
				c.fail(e.Args[i].Span, "%s has no variant %s", got, l)
			}
		}
		for _, f := range got.Fields {
			if rest == nil && !slices.ContainsFunc(fields, func(g Field) bool { return g.Name == f.Name }) {
				c.fail(e.Span, "there is no case for the variant %s", f.Name)
			}
		}
	}
	if why := c.unify(got, newRow(syntax.SumType, fields, rest)); why != nil {
		c.fail(value.Span, "this has the type %s, which does not fit the cases: %s", got, why)
	}
	for i, op := range ops {
		c.expect(e.Args[2*i+2], op, "the case "+e.Args[2*i+1].Name)
	}
	return result
}
