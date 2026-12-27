package specgen

import (
	"fmt"
	"slices"
	"strings"
)

// library is a module of NewLibrary.
type library struct {
	name   string
	consts []variable
	// defs are the definitions that another module can use, with their names in it.
	defs []*definition
}

// importAs writes an import of a module, and lets the expressions after it use its definitions.
func (g *generator) importAs(l *library, into *library) string {
	add := func(prefix string, defs []*definition) {
		for _, d := range defs {
			c := *d
			c.name = prefix + d.name
			g.defs = append(g.defs, &c)
		}
	}
	if len(l.consts) > 0 {
		var out string
		// Quint takes the last one if two instances have no prefix.
		star := false
		for range 1 + g.IntN(2) {
			var values []string
			for _, c := range l.consts {
				g.at = Use{Outer: "constant"}
				g.pure = true
				values = append(values, c.name+" = "+g.expr(c.of, 1))
				g.pure = false
			}
			head := fmt.Sprintf("  import %s(%s)", l.name, strings.Join(values, ", "))
			if !star && g.IntN(3) == 0 {
				star = true
				out += head + ".*\n"
				add("", l.defs)
				continue
			}
			p := g.name("P")
			out += head + " as " + p + "\n"
			add(p+"::", l.defs)
		}
		return out
	}
	switch g.IntN(4) {
	case 0:
		p := g.name("Q")
		add(p+"::", l.defs)
		return fmt.Sprintf("  import %s as %s\n", l.name, p)
	case 1:
		add(l.name+"::", l.defs)
		return fmt.Sprintf("  import %s\n", l.name)
	case 2:
		var out string
		for _, d := range l.defs {
			if g.IntN(2) == 0 {
				out += fmt.Sprintf("  import %s.%s\n", l.name, d.name)
				add("", []*definition{d})
			}
		}
		return out
	}
	add("", l.defs)
	out := fmt.Sprintf("  import %s.*\n", l.name)
	if len(into.consts) == 0 && g.IntN(2) == 0 {
		// Those that import this module see the definitions, too.
		out += fmt.Sprintf("  export %s.*\n", l.name)
		into.defs = append(into.defs, l.defs...)
	}
	return out
}

// NewLibrary writes modules that import each other in many ways, and n expressions with the definitions of all.
func NewLibrary(seed uint64, n, depth int) *Values {
	g := newGenerator(seed)
	text := "module base {\n" + prelude + sumTypes() + "}\n"
	var all []*library
	out := &Values{Uses: g.uses}
	for i := range 4 {
		last := i == 3
		l := &library{name: fmt.Sprintf("m%d", i)}
		if last {
			l.name = "main"
		}
		g.scope, g.defs = nil, nil
		body := "  import base.*\n"
		if !last && g.IntN(2) == 0 {
			for range 1 + g.IntN(2) {
				c := variable{name: g.name("N"), of: g.typ(1)}
				l.consts = append(l.consts, c)
				body += fmt.Sprintf("  const %s: %v\n", c.name, c.of)
			}
			g.scope = append(g.scope, l.consts...)
		}
		for j, m := range all {
			// A module that comes by two ways is the same one.
			if last || j == len(all)-1 || g.IntN(2) == 0 {
				body += g.importAs(m, l)
			}
		}
		if last {
			body += "  var s: int\n  action init = s' = 0\n"
		}
		own := len(g.defs)
		for range 3 {
			body += g.define(depth - 1)
		}
		l.defs = append(l.defs, g.defs[own:]...)
		if last {
			for k := range n {
				name := fmt.Sprintf("c_%d", k)
				out.Names = append(out.Names, name)
				g.at = Use{Outer: "case"}
				if k%2 == 0 {
					// Call a definition of a module.
					d := pick(g, g.defs)
					kind := "call"
					if d.operator {
						kind = "callOperator"
					}
					c := g.all[slices.IndexFunc(g.all, func(c *construct) bool { return c.name == kind })]
					slots, form := g.prepare(c, d.result)
					body += fmt.Sprintf("  def %s = %s\n", name, g.write(c, slots, form, 2))
					continue
				}
				body += fmt.Sprintf("  def %s = %s\n", name, g.expr(g.typ(1), depth))
			}
		}
		text += "module " + l.name + " {\n" + body + "}\n"
		all = append(all, l)
	}
	out.Text = g.finish(text)
	return out
}
