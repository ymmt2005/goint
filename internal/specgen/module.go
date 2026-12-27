package specgen

import (
	"fmt"
	"slices"
	"strings"
)

// Values is a module with expressions, and what is in it.
type Values struct {
	// Text is the spec. Its module main has the initial action init, which leaves no choice.
	Text string
	// Names are the definitions to evaluate in the state after init.
	Names []string
	Uses  map[Use]int
}

// define writes a definition for the module, and lets the expressions after it use it. A definition with operators as parameters calls none,
// since Quint confuses the parameters of calls in each other.
func (g *generator) define(depth int) string {
	d := &definition{name: g.name("h"), result: g.typ(1)}
	var params []string
	n := len(g.scope)
	for range g.IntN(4) {
		t := g.typ(1)
		if g.IntN(5) == 0 {
			t = oper(g.typ(1), g.typ(1))
			d.operator = true
		}
		p := g.name("p")
		d.params = append(d.params, t)
		params = append(params, fmt.Sprintf("%s: %v", p, t))
		g.scope = append(g.scope, variable{name: p, of: t})
	}
	g.at = Use{Outer: "definition"}
	g.pure = g.IntN(2) == 0
	if d.operator {
		g.inOperator++
		defer func() { g.inOperator-- }()
	}
	body := g.expr(d.result, depth)
	g.scope = g.scope[:n]
	d.state = !g.pure
	qualifier := "val"
	if len(params) > 0 {
		qualifier = "def"
	}
	if g.pure {
		qualifier = "pure " + qualifier
	}
	g.pure = false
	head := d.name
	if len(params) > 0 {
		head += "(" + strings.Join(params, ", ") + ")"
	}
	g.defs = append(g.defs, d)
	return fmt.Sprintf("  %s %s: %v = %s\n", qualifier, head, d.result, body)
}

// operator writes a definition without parameters that gives an operator, which uses names of its own. It returns an expression with calls from several depths,
// too.
func (g *generator) operator(depth int) (def, calls string) {
	name, from, to := g.name("o"), g.typ(1), g.typ(1)
	g.at = Use{Outer: "definition"}
	def = fmt.Sprintf("  def %s = %s\n", name, g.block(oper(to, from), func(t *typ) string { return g.expr(t, depth) }))
	def += fmt.Sprintf("  def %s_deep(a, b, c, x) = { val t = (a, b, c); second(t, %s(x)) }\n", name, name)
	g.at = Use{Outer: "case"}
	calls = fmt.Sprintf("(%s(%s), %s_deep(1, 2, 3, %s), %s(%s))", name, g.expr(from, 1), name, g.expr(from, 1), name, g.expr(from, 1))
	g.scope = append(g.scope, variable{name: name, of: oper(to, from), state: true})
	return def, calls
}

// state declares variables, and returns the initial action.
func (g *generator) state(n int) (vars, init string) {
	var sets []string
	for range n {
		v := variable{name: g.name("s"), of: g.typ(1), state: true}
		vars += fmt.Sprintf("  var %s: %v\n", v.name, v.of)
		sets = append(sets, v.name+"' = "+g.literal(v.of))
		g.scope = append(g.scope, v)
	}
	return vars, "  action init = all { " + strings.Join(sets, ", ") + " }\n"
}

// NewValues writes a module with n expressions. If fails is true, some of them have no value.
func NewValues(seed uint64, n, depth int, fails bool) *Values {
	g := newGenerator(seed)
	g.fails = fails
	vars, init := g.state(3)
	text := "module main {\n" + prelude + sumTypes() + vars
	var helpers string
	for range 6 {
		helpers += g.define(depth - 1)
	}
	out := &Values{Uses: g.uses}
	var cases string
	for i := range 3 {
		def, calls := g.operator(depth - 1)
		helpers += def
		out.Names = append(out.Names, fmt.Sprintf("c_operator%d", i))
		cases += fmt.Sprintf("  def c_operator%d = %s\n", i, calls)
	}
	for i := range n {
		name := fmt.Sprintf("c_%d", i)
		out.Names = append(out.Names, name)
		g.at = Use{Outer: "case"}
		cases += fmt.Sprintf("  def %s = %s\n", name, g.expr(g.typ(1), depth))
	}
	out.Text = g.finish(text + helpers + init + cases + "}\n")
	return out
}

// NewPairs writes a module with an expression for each use, so that this construct is in this place.
func NewPairs(seed uint64, uses []Use) *Values {
	g := newGenerator(seed)
	vars, init := g.state(3)
	text := "module main {\n" + prelude + sumTypes() + vars
	out := &Values{Uses: g.uses}
	var cases string
	for i, u := range uses {
		find := func(name string) *construct {
			return g.all[slices.IndexFunc(g.all, func(c *construct) bool { return c.name == name })]
		}
		outer, inner := find(u.Outer), find(u.Inner)
		for try := 0; g.uses[u] == 0; try++ {
			if try == 1000 {
				panic(fmt.Sprintf("%v is not possible", u))
			}
			t, ok := g.fit(outer, u.Slot, inner)
			if !ok {
				continue
			}
			slots, form := g.prepare(outer, t)
			g.force = map[int]*construct{u.Slot: inner}
			g.at = Use{Outer: "case"}
			name := fmt.Sprintf("c_%d_%d", i, try)
			text := g.write(outer, slots, form, 2)
			g.force = nil
			if g.uses[u] > 0 {
				out.Names = append(out.Names, name)
				cases += fmt.Sprintf("  def %s = %s\n", name, text)
			}
		}
	}
	out.Text = g.finish(text + init + cases + "}\n")
	return out
}
