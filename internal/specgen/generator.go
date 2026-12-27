// Package specgen writes random specs that are correct by construction, for tests. A spec has all types and operators of Quint, definitions of
// its own with operators as parameters, instances of modules, actions with random choices, and tests.
//
// The table in table.go has the constructs of the language. The generator puts them into each other, and counts which ones it has put where.
package specgen

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"slices"
	"strings"
	"sync"
)

// Use is a construct as an argument of another one.
type Use struct {
	Outer string
	Slot  int
	Inner string
}

type generator struct {
	*rand.Rand
	all []*construct
	// uses counts what is where.
	uses map[Use]int
	// names is the number of the last name.
	names int
	scope []variable
	defs  []*definition
	// fails allows constructs that fail for some arguments.
	fails bool
	// pure forbids the state.
	pure bool
	// translatable leaves out what Quint cannot translate to TLA+: a lambda with several _, and some polymorphic operators as arguments.
	translatable bool
	// nested allows calls of definitions with operators as parameters in each other.
	nested bool
	// inOperator is more than 0 in an argument of a definition with an operator as its parameter. Quint confuses the parameters of nested ones.
	inOperator int
	// at is where the next expression is.
	at Use
	// force makes an expression in one place be a certain construct.
	force map[int]*construct
}

type variable struct {
	name  string
	of    *typ
	state bool
}

// definition is one of a module that the expressions can use.
type definition struct {
	name   string
	params []*typ
	result *typ
	// state says that it reads the state.
	state bool
	// operator says that a parameter is an operator.
	operator bool
}

func newGenerator(seed uint64) *generator {
	return &generator{Rand: rand.New(rand.NewPCG(seed, 1)), all: constructs(), uses: map[Use]int{}}
}

func pick[T any](g *generator, from []T) T { return from[g.IntN(len(from))] }

func (g *generator) name(prefix string) string {
	g.names++
	return fmt.Sprintf("%s%d", prefix, g.names)
}

type sum struct {
	name     string
	variants []string
	has      []*typ
}

// sums are the types with variants, and what each variant has. A nil is for nothing.
var sums = []sum{
	{"Color", []string{"Red", "Green"}, []*typ{nil, nil}},
	{"Shape", []string{"Dot", "Line", "Box"}, []*typ{nil, intType, {kind: "rec", names: []string{"wide", "high"}, args: []*typ{boolType, intType}}}},
	{"Tree", []string{"Leaf", "Fork"}, []*typ{{kind: "sum", name: "Color"}, {kind: "tup", args: []*typ{intType, {kind: "Set", args: []*typ{boolType}}}}}},
}

func sumTypes() string {
	var b strings.Builder
	for _, s := range sums {
		fmt.Fprintf(&b, "  type %s =", s.name)
		for i, v := range s.variants {
			if i > 0 {
				b.WriteString(" |")
			}
			b.WriteString(" " + v)
			if s.has[i] != nil {
				fmt.Fprintf(&b, "(%v)", s.has[i])
			}
		}
		b.WriteString("\n")
	}
	return b.String()
}

// typ returns a type for values. depth limits how deep it is.
func (g *generator) typ(depth int) *typ {
	n := 13
	if depth == 0 {
		n = 7
	}
	switch g.IntN(n) {
	case 0, 1, 2:
		return intType
	case 3, 4:
		return boolType
	case 5:
		return strType
	case 6:
		return &typ{kind: "sum", name: sums[g.IntN(len(sums))].name}
	case 7, 8:
		return &typ{kind: "Set", args: []*typ{g.typ(depth - 1)}}
	case 9:
		return &typ{kind: "List", args: []*typ{g.typ(depth - 1)}}
	case 10:
		return &typ{kind: "Map", args: []*typ{g.typ(0), g.typ(depth - 1)}}
	case 11:
		if g.IntN(2) == 0 {
			return &typ{kind: "sum", name: "Opt", args: []*typ{g.typ(depth - 1)}}
		}
		t := &typ{kind: "tup", args: []*typ{g.typ(depth - 1), g.typ(depth - 1)}}
		if g.IntN(3) == 0 {
			t.args = append(t.args, g.typ(0))
		}
		return t
	}
	t := &typ{kind: "rec", names: []string{"a", "b", "c"}[:1+g.IntN(3)]}
	for range t.names {
		t.args = append(t.args, g.typ(depth-1))
	}
	return t
}

// literal writes a value without anything else.
func (g *generator) literal(t *typ) string {
	several := func(n int, f func(i int) string) string {
		var out []string
		for i := range n {
			out = append(out, f(i))
		}
		return strings.Join(out, ", ")
	}
	switch t.kind {
	case "int":
		return pick(g, []string{"0", "1", "2", "3", "(-1)", "(-2)", "0x4", "1_0"})
	case "bool":
		return pick(g, []string{"true", "false"})
	case "str":
		return pick(g, []string{`"a"`, `"b"`, `"c d"`})
	case "Set":
		return "Set(" + several(g.IntN(3), func(int) string { return g.literal(t.args[0]) }) + ")"
	case "List":
		return "[" + several(g.IntN(3), func(int) string { return g.literal(t.args[0]) }) + "]"
	case "Map":
		if g.IntN(3) == 0 {
			return "Map()"
		}
		return "Map(" + g.literal(t.args[0]) + " -> " + g.literal(t.args[1]) + ")"
	case "tup":
		return "(" + several(len(t.args), func(i int) string { return g.literal(t.args[i]) }) + ")"
	case "rec":
		return "{ " + several(len(t.args), func(i int) string { return t.names[i] + ": " + g.literal(t.args[i]) }) + " }"
	case "sum":
		if t.name == "Opt" {
			return pick(g, []string{"None", "Some(" + g.literal(t.args[0]) + ")"})
		}
		for _, s := range sums {
			if s.name == t.name {
				i := g.IntN(len(s.variants))
				if s.has[i] == nil {
					return s.variants[i]
				}
				return s.variants[i] + "(" + g.literal(s.has[i]) + ")"
			}
		}
	}
	panic("no literal for " + t.String())
}

// variables returns the names in scope with a type.
func (g *generator) variables(t *typ) (out []string) {
	for i, v := range g.scope {
		if same(v.of, t) && !(g.pure && v.state) && !slices.ContainsFunc(g.scope[i+1:], func(o variable) bool { return o.name == v.name }) {
			out = append(out, v.name)
		}
	}
	return out
}

// use notes that a construct is in the current place.
func (g *generator) use(name string) { g.uses[Use{g.at.Outer, g.at.Slot, name}]++ }

// expr writes an expression that has a type. Nothing around it can change what it means.
func (g *generator) expr(t *typ, depth int) string {
	names := g.variables(t)
	if len(names) > 0 && (depth <= 0 || g.IntN(4) == 0) {
		g.use("name")
		return pick(g, names)
	}
	if depth <= 0 {
		g.use("literal")
		return g.literal(t)
	}
	for {
		c := pick(g, g.all)
		// Most constructs that have a type of their own fit rarely, so those for all types would be everywhere.
		if (c.result != nil && c.result.kind == "var" || c.special != nil) && g.IntN(3) > 0 {
			continue
		}
		if !g.allowed(c) {
			continue
		}
		if slots, form := g.prepare(c, t); form != "" {
			return g.write(c, slots, form, depth)
		}
	}
}

func (g *generator) allowed(c *construct) bool {
	return (g.fails || !c.fails) && !(c.userOperator && g.inOperator > 0 && !g.nested)
}

// prepare finds the arguments that a construct needs to get a type.
func (g *generator) prepare(c *construct, t *typ) ([]slot, string) {
	if c.special != nil {
		return c.special(g, t)
	}
	b := binding{}
	if !match(c.result, t, b) {
		return nil, ""
	}
	slots := slices.Clone(c.slots)
	for i, s := range slots {
		slots[i].of = b.put(s.of, func() *typ { return g.typ(1) })
	}
	form := pick(g, c.forms)
	for g.translatable && strings.Contains(form, "def %g =") {
		form = pick(g, c.forms)
	}
	return slots, form
}

// mark is an argument or a new name in a form.
var mark = regexp.MustCompile(`\$(\d)(?:<([%=][^>]*)>)?|%([a-z])|;`)

func (g *generator) write(c *construct, slots []slot, form string, depth int) string {
	g.use(c.name)
	outer, force := g.at, g.force
	g.force = nil
	defer func() { g.at, g.force = outer, force }()
	names := map[string]string{}
	named := func(x string) string {
		if names[x] == "" {
			names[x] = g.name(x)
		}
		return names[x]
	}
	return mark.ReplaceAllStringFunc(form, func(m string) string {
		switch m[0] {
		case ';':
			// Without this mark, a parenthesis after a definition would belong to it. finish takes it away where it is not necessary.
			return m
		case '%':
			return named(m[1:])
		}
		i := int(m[1] - '0')
		g.at = Use{Outer: c.name, Slot: i}
		s := slots[i]
		if s.of.kind == "oper" && c.userOperator {
			g.inOperator++
			defer func() { g.inOperator-- }()
		}
		if c.name == "twice" && !g.pure {
			// Quint wants the same effect for the parameter and the result of the operator.
			g.pure = true
			defer func() { g.pure = false }()
		}
		write := func(t *typ) string {
			if f := force[i]; f != nil {
				for range 1000 {
					if slots, form := g.prepare(f, t); form != "" {
						return g.write(f, slots, form, depth-1)
					}
				}
			}
			return g.expr(t, depth-1)
		}
		switch {
		case s.digits:
			return pick(g, []string{"1", "2", "3", "0x2"})
		case s.few:
			return "Set(" + g.literal(s.of.args[0]) + ", " + g.literal(s.of.args[0]) + ")"
		case s.of.kind != "oper":
			return write(s.of)
		case len(m) > 2:
			var params []string
			for p := range strings.SplitSeq(m[3:len(m)-1], ", ") {
				if p[0] == '=' {
					params = append(params, p[1:])
				} else {
					params = append(params, named(p[1:]))
				}
			}
			return g.body(s.of, params, write)
		}
		return g.lambda(s.of, write)
	})
}

// next finds what follows a definition.
var next = regexp.MustCompile(`; (\w+)`)

// finish leaves out some of the semicolons.
func (g *generator) finish(text string) string {
	return next.ReplaceAllStringFunc(text, func(m string) string {
		if slices.Contains([]string{"; and", "; or", "; iff", "; implies"}, m) || m[2] >= '0' && m[2] <= '9' || g.IntN(2) == 0 {
			return m
		}
		return "\n" + m[2:]
	})
}

// body writes the body of an operator with names for its parameters.
func (g *generator) body(t *typ, params []string, write func(*typ) string) string {
	n := len(g.scope)
	for i, p := range params {
		g.scope = append(g.scope, variable{name: p, of: t.args[i]})
	}
	defer func() { g.scope = g.scope[:n] }()
	return write(t.args[len(params)])
}

// block writes a block that gives an operator, which can use a name in the block.
func (g *generator) block(t *typ, write func(*typ) string) string {
	of, name := g.typ(1), g.name("k")
	value := g.expr(of, 1)
	scope := len(g.scope)
	g.scope = append(g.scope, variable{name: name, of: of})
	g.inOperator++
	defer func() { g.scope, g.inOperator = g.scope[:scope], g.inOperator-1 }()
	out := "{ val " + name + " = " + value + "; "
	last := func() string { return g.lambda(t, write) + " }" }
	if len(t.args) != 2 || g.IntN(2) == 0 {
		return out + last()
	}
	// The block has an operator of its own, and uses it before it gives one, or gives it.
	h, j, m := g.name("h"), g.name("j"), g.name("m")
	inner := "{ def " + h + " = { val " + m + " = " + g.expr(of, 1) + "; "
	g.scope = append(g.scope, variable{name: m, of: of})
	inner += last() + "; "
	g.scope = g.scope[:scope+1]
	call := h + "(" + g.expr(t.args[0], 1) + ")"
	switch g.IntN(4) {
	case 0:
		inner += "val " + m + " = " + call + "; " + h
	case 1:
		inner += "val " + m + " = " + call + "; " + j + " => " + h + "(" + j + ")"
	case 2:
		inner += "{ def " + j + "(" + m + ") = " + h + "(" + m + "); " + j + " }"
	default:
		inner += g.lambda(t, func(t *typ) string { return "second(" + call + ", " + write(t) + ")" })
	}
	return out + inner + " } }"
}

// lambda writes an operator that is an argument.
func (g *generator) lambda(t *typ, write func(*typ) string) string {
	n := len(t.args) - 1
	if names := g.variables(t); len(names) > 0 && g.IntN(2) == 0 {
		return pick(g, names)
	}
	if g.force == nil && g.IntN(4) == 0 {
		// The name of a definition is an operator, too.
		for _, d := range g.defs {
			if len(d.params) == n && !d.operator && same(d.result, t.args[n]) && slices.EqualFunc(d.params, t.args[:n], same) && !(d.state && g.pure) {
				return d.name
			}
		}
	}
	if n == 1 && t.args[0].kind == "tup" && g.IntN(2) == 0 {
		// The parameters are the parts of the tuple.
		var params []string
		for range t.args[0].args {
			params = append(params, g.name("t"))
		}
		body := g.body(&typ{kind: "oper", args: append(slices.Clone(t.args[0].args), t.args[1])}, params, write)
		return "((" + strings.Join(params, ", ") + ")) => " + body
	}
	if !g.translatable && g.force == nil && !g.pure && g.inOperator == 0 && g.IntN(8) == 0 {
		return g.block(t, write)
	}
	var params []string
	for range n {
		params = append(params, g.name("x"))
	}
	body := g.body(t, params, write)
	for i, p := range params {
		if !regexp.MustCompile(`\b`+p+`\b`).MatchString(body) && g.IntN(2) == 0 && !(g.translatable && i > 0 && slices.Contains(params, "_")) {
			params[i] = "_"
		}
	}
	if n == 1 && g.IntN(2) == 0 {
		return params[0] + " => " + body
	}
	return "(" + strings.Join(params, ", ") + ") => " + body
}

// Uses returns all places for all constructs that are possible, without those that can fail. It takes a second to find them, so this happens once.
var Uses = sync.OnceValue(func() []Use {
	g := newGenerator(0)
	var out []Use
	for _, outer := range g.all {
		for _, inner := range g.all {
			if outer.fails || inner.fails {
				continue
			}
			for i := range 4 {
				if _, ok := g.fit(outer, i, inner); ok {
					out = append(out, Use{outer.name, i, inner.name})
				}
			}
		}
	}
	return out
})

// fit finds a type for a construct with which another one can be its argument i.
func (g *generator) fit(outer *construct, i int, inner *construct) (t *typ, ok bool) {
	if inner.userOperator && outer.userOperator {
		return nil, false
	}
	for range 400 {
		t := g.typ(2)
		slots, form := g.prepare(outer, t)
		if form == "" || i >= len(slots) || slots[i].few || slots[i].digits || !strings.Contains(form, fmt.Sprintf("$%d", i)) {
			continue
		}
		of := slots[i].of
		if of.kind == "oper" {
			of = of.args[len(of.args)-1]
		}
		if _, form := g.prepare(inner, of); form != "" {
			return t, true
		}
	}
	return nil, false
}
