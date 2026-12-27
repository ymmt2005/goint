package specgen

import (
	"fmt"
	"strings"
)

// layers writes small definitions that pass their operators on to each other, and lets the expressions after it use them. Each takes an operator
// from a type to the same one, and perhaps a second one. Random expressions of all kinds almost never get to do this several times.
func (g *generator) layers(n int) string { return g.layersOf(g.typ(0), n) }

func (g *generator) layersOf(t *typ, n int) string {
	op := oper(t, t)
	var all []*definition
	var out strings.Builder
	for range n {
		d := &definition{name: g.name("l"), params: []*typ{op, t}, result: t, operator: true}
		f, x := g.name("f"), g.name("x")
		w := &layer{generator: g, below: all, of: t, operators: []string{f}, values: []string{x}}
		params := fmt.Sprintf("%s: %v, %s: %v", f, op, x, t)
		if g.IntN(3) == 0 {
			d.params = append(d.params, op)
			h := g.name("f")
			w.operators = append(w.operators, h)
			params += fmt.Sprintf(", %s: %v", h, op)
		}
		fmt.Fprintf(&out, "  def %s(%s): %v = %s\n", d.name, params, t, w.value(3))
		all = append(all, d)
	}
	g.defs = append(g.defs, all...)
	return out.String()
}

// layer writes the body of one of the definitions.
type layer struct {
	*generator
	below []*definition
	of    *typ
	// operators and values are the names that the expression can use.
	operators, values []string
}

func (l *layer) value(depth int) string {
	if depth == 0 {
		return pick(l.generator, l.values)
	}
	switch l.IntN(12) {
	case 0:
		return pick(l.generator, l.values)
	case 1:
		return l.literal(l.of)
	case 2, 3:
		return pick(l.generator, l.operators) + "(" + l.value(depth-1) + ")"
	case 4, 5, 6:
		v := l.name("v")
		first := l.value(depth - 1)
		return fmt.Sprintf("{ val %s = %s; %s }", v, first, l.with(v, "", depth))
	case 7:
		k, h := l.name("k"), l.name("g")
		body := l.with(k, "", depth)
		return fmt.Sprintf("{ def %s(%s) = %s; %s }", h, k, body, l.with("", h, depth))
	case 8:
		if l.of.kind == "bool" {
			// This makes a value of an action.
			return "not(" + l.value(depth-1) + ")"
		}
		return "second(" + l.value(depth-1) + ", " + l.value(depth-1) + ")"
	case 9:
		return fmt.Sprintf("(if (%s == %s) %s else %s)", l.value(0), l.literal(l.of), l.value(depth-1), l.value(depth-1))
	}
	if len(l.below) == 0 {
		return l.value(depth - 1)
	}
	d := pick(l.generator, l.below)
	args := []string{l.operator(depth - 1), l.value(depth - 1)}
	if len(d.params) > 2 {
		args = append(args, l.operator(depth-1))
	}
	return d.name + "(" + strings.Join(args, ", ") + ")"
}

// with writes a value that can use one more name.
func (l *layer) with(value, operator string, depth int) string {
	inner := *l
	if value != "" {
		inner.values = append(l.values[:len(l.values):len(l.values)], value)
	}
	if operator != "" {
		inner.operators = append(l.operators[:len(l.operators):len(l.operators)], operator)
	}
	return inner.value(depth - 1)
}

func (l *layer) operator(depth int) string {
	if depth <= 0 || l.IntN(3) > 0 {
		f := pick(l.generator, l.operators)
		if !l.translatable && l.IntN(3) == 0 {
			// The operator comes out of a block.
			return "{ val " + l.name("b") + " = " + l.value(max(depth, 0)) + "; " + f + " }"
		}
		return f
	}
	k := l.name("k")
	return k + " => " + l.with(k, "", depth)
}

// NewLayers writes a module with n layers of definitions on conditions, and a step that calls the last ones. Its argument operator is what the
// step gives them: an expression that can use the name k.
func NewLayers(seed uint64, n int, operator string) string {
	g := newGenerator(seed)
	g.nested = true
	layers := g.layersOf(boolType, n)
	d := g.defs[len(g.defs)-1]
	args := []string{"k => " + operator, "x == 1", "k => " + operator}[:len(d.params)]
	return g.finish("module main {\n" + prelude + "  var x: int\n" + layers + "  action coin = { nondet c = Set(true, false).oneOf(); c }\n" +
		"  action init = x' = 1\n  action step = all { " + d.name + "(" + strings.Join(args, ", ") + "), x' = x }\n}\n")
}
