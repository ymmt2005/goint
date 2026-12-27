package specgen

import (
	"fmt"
	"slices"
	"strings"
)

// specials are the constructs whose arguments depend on names: fields, variants and definitions.
func specials() []*construct {
	return []*construct{
		{name: "record", special: record},
		{name: "field", special: field},
		{name: "withField", special: withField},
		{name: "spread", special: spread},
		{name: "fieldNames", special: fieldNames},
		{name: "unpackRecord", special: unpackRecord},
		{name: "variant", special: variant},
		{name: "match", special: matchSum},
		{name: "matchSome", special: matchSome},
		{name: "localDef", special: localDef},
		{name: "localOperator", special: localOperator, userOperator: true},
		{name: "call", special: call},
		{name: "callOperator", special: callOperator, userOperator: true},
		{name: "callParameter", special: callParameter},
	}
}

func values(ts ...*typ) (out []slot) {
	for _, t := range ts {
		out = append(out, slot{of: t})
	}
	return out
}

func oper(result *typ, params ...*typ) *typ {
	return &typ{kind: "oper", args: append(slices.Clone(params), result)}
}

func record(g *generator, t *typ) ([]slot, string) {
	if t.kind != "rec" {
		return nil, ""
	}
	var fields, args []string
	for i, n := range t.names {
		fields = append(fields, fmt.Sprintf("%s: $%d", n, i))
		args = append(args, fmt.Sprintf("%q, $%d", n, i))
	}
	return values(t.args...), pick(g, []string{"{ " + strings.Join(fields, ", ") + " }", "{ " + strings.Join(fields, ", ") + ", }", "Rec(" + strings.Join(args, ", ") + ")"})
}

// field takes a value out of a record.
func field(g *generator, t *typ) ([]slot, string) {
	r := &typ{kind: "rec", names: []string{"a", "b", "c"}[:1+g.IntN(3)]}
	at := g.IntN(len(r.names))
	for i := range r.names {
		if i == at {
			r.args = append(r.args, t)
		} else {
			r.args = append(r.args, g.typ(0))
		}
	}
	return values(r), pick(g, []string{"$0." + r.names[at], fmt.Sprintf("field($0, %q)", r.names[at])})
}

func withField(g *generator, t *typ) ([]slot, string) {
	if t.kind != "rec" {
		return nil, ""
	}
	i := g.IntN(len(t.names))
	return values(t, t.args[i]), pick(g, []string{fmt.Sprintf("$0.with(%q, $1)", t.names[i]), fmt.Sprintf("with($0, %q, $1)", t.names[i])})
}

func spread(g *generator, t *typ) ([]slot, string) {
	if t.kind != "rec" {
		return nil, ""
	}
	i := g.IntN(len(t.names))
	return values(t, t.args[i]), fmt.Sprintf("{ ...$0, %s: $1 }", t.names[i])
}

func fieldNames(g *generator, t *typ) ([]slot, string) {
	if t.kind != "Set" || t.args[0].kind != "str" {
		return nil, ""
	}
	return values(&typ{kind: "rec", names: []string{"a", "b"}, args: []*typ{g.typ(1), g.typ(0)}}), pick(g, []string{"$0.fieldNames()", "fieldNames($0)"})
}

// unpackRecord gives names to the fields. They are those of the fields, so no name around it is the same.
func unpackRecord(g *generator, t *typ) ([]slot, string) {
	a, b := g.name("f"), g.name("f")
	r := &typ{kind: "rec", names: []string{a, b}, args: []*typ{g.typ(1), g.typ(0)}}
	return values(r, oper(t, r.args...)), fmt.Sprintf("{ val { %s, %s } = $0; $1<=%s, =%s> }", a, b, a, b)
}

func variant(g *generator, t *typ) ([]slot, string) {
	for _, s := range sums {
		if t.kind == "sum" && s.name == t.name {
			i := g.IntN(len(s.variants))
			if s.has[i] == nil {
				return nil, s.variants[i]
			}
			return values(s.has[i]), s.variants[i] + "($0)"
		}
	}
	return nil, ""
}

func matchSum(g *generator, t *typ) ([]slot, string) {
	s := pick(g, sums)
	slots := values(&typ{kind: "sum", name: s.name})
	var cases []string
	for i, v := range s.variants {
		if s.has[i] == nil {
			cases = append(cases, fmt.Sprintf("%s => $%d", v, i+1))
			slots = append(slots, slot{of: t})
		} else {
			cases = append(cases, fmt.Sprintf("%s(%%%c) => $%d<%%%c>", v, 'p'+rune(i), i+1, 'p'+rune(i)))
			slots = append(slots, slot{of: oper(t, s.has[i])})
		}
	}
	return slots, "(match $0 { | " + strings.Join(cases, " | ") + " })"
}

// matchSome leaves out some variants.
func matchSome(g *generator, t *typ) ([]slot, string) {
	s := pick(g, sums)
	i := g.IntN(len(s.variants))
	label := s.variants[i]
	if s.has[i] != nil {
		label += "(_)"
	}
	return values(&typ{kind: "sum", name: s.name}, t, t), fmt.Sprintf("(match $0 { %s => $1 | _ => $2 })", label)
}

// localDef is a definition with parameters inside an expression.
func localDef(g *generator, t *typ) ([]slot, string) {
	p := g.typ(1)
	if g.IntN(3) == 0 {
		q := g.typ(0)
		return values(oper(t, p, q), p, q), pick(g, []string{
			"{ def %f(%x, %y) = $0<%x, %y>; %f($1, $2) }",
			fmt.Sprintf("{ def %%f(%%x: %v, %%y: %v): %v = $0<%%x, %%y>; %%f($1, $2) }", p, q, t),
		})
	}
	return values(oper(t, p), p), pick(g, []string{
		"{ def %f(%x) = $0<%x>; %f($1) }",
		"{ def %f(%x) = $0<%x>; $1.%f() }",
		"{ def %f(%x) = $0<%x>; def %g = %f; %g($1) }",
		"{ def %f(%x) = $0<%x>; val %v = $1; %f(%v) }",
		fmt.Sprintf("{ def %%f(%%x: %v): %v = $0<%%x>; %%f($1) }", p, t),
		fmt.Sprintf("{ def %%f: (%v) => %v = %%x => $0<%%x>; %%f($1) }", p, t),
	})
}

// localOperator is one whose parameter is an operator.
func localOperator(g *generator, t *typ) ([]slot, string) {
	if g.translatable {
		return nil, ""
	}
	p := g.typ(1)
	return values(p, oper(t, p)), pick(g, []string{
		"{ def %f(%g) = %g($0); %f($1) }",
		"{ def %f(%g, %x) = %g(%x); %f($1, $0) }",
	})
}

func (g *generator) call(t *typ, operator bool) ([]slot, string) {
	var fit []*definition
	for _, d := range g.defs {
		if d.operator == operator && same(d.result, t) && !(d.state && g.pure) {
			fit = append(fit, d)
		}
	}
	if len(fit) == 0 {
		return nil, ""
	}
	d := pick(g, fit)
	if len(d.params) == 0 {
		return nil, d.name
	}
	var args []string
	for i := range d.params {
		args = append(args, fmt.Sprintf("$%d", i))
	}
	form := d.name + "(" + strings.Join(args, ", ") + ")"
	if d.params[0].kind != "oper" && g.IntN(2) == 0 {
		form = "$0." + d.name + "(" + strings.Join(args[1:], ", ") + ")"
	}
	return values(d.params...), form
}

func call(g *generator, t *typ) ([]slot, string)         { return g.call(t, false) }
func callOperator(g *generator, t *typ) ([]slot, string) { return g.call(t, true) }

// callParameter calls an operator that is a parameter.
func callParameter(g *generator, t *typ) ([]slot, string) {
	for _, v := range g.scope {
		if v.of.kind == "oper" && same(v.of.args[len(v.of.args)-1], t) {
			var args []string
			for i := range len(v.of.args) - 1 {
				args = append(args, fmt.Sprintf("$%d", i))
			}
			return values(v.of.args[:len(v.of.args)-1]...), v.name + "(" + strings.Join(args, ", ") + ")"
		}
	}
	return nil, ""
}
