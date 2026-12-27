package specgen

import (
	"fmt"
	"slices"
	"strings"
)

// Model is a spec with a state machine.
type Model struct {
	// Files has the text of each file. The first module to run is main in main.qnt.
	Files map[string]string
	// Invariants and Tests are names in main.
	Invariants, Tests []string
	Uses              map[Use]int
}

// Options say what a model has.
type Options struct {
	// Depth is how deep the constructs are in each other.
	Depth int
	// Passed allows actions as arguments. quint test runs these only once, before the call.
	Passed bool
	// Nested allows calls of definitions with operators as parameters in each other. The evaluators of Quint confuse the parameters, and TLC does not.
	Nested bool
	// Translatable leaves out what Quint cannot translate for TLC.
	Translatable bool
	// Tests is how many tests there are.
	Tests int
	// Fails allows values that fail in some states, such as a missing key of a map. The initial action never does.
	Fails bool
}

// machine writes actions.
type machine struct {
	*generator
	Options
	vars []variable
	// norms are the operators that map a value to one of a few, by the variable.
	norms map[string]string
	// steps are definitions of actions that set all variables.
	steps []*definition
	// certain forbids random choices, so that a test always has the same result.
	certain bool
	// inTest makes most conditions true, since a test ends at the first false one.
	inTest bool
	// inPassed is more than 0 inside an action that is an argument.
	inPassed int
}

// few writes an expression for the value x that is one of a few values, and the same for these.
func (g *generator) few(t *typ, x string) string {
	inner := func(t *typ, f func(v string) string) string {
		v := g.name("n")
		return strings.ReplaceAll(f(v), "#", g.few(t, v))
	}
	switch t.kind {
	case "int":
		return fmt.Sprintf("(if (%s < 0) 0 else if (%s > 2) 2 else %s)", x, x, x)
	case "bool":
		return x
	case "str":
		return fmt.Sprintf(`(if (Set("a", "b").contains(%s)) %s else "a")`, x, x)
	case "Set":
		return inner(t.args[0], func(v string) string { return fmt.Sprintf("%s.map(%s => #)", x, v) })
	case "List":
		return inner(t.args[0], func(v string) string {
			return fmt.Sprintf("%s.foldl([], (l%s, %s) => (if (l%s.length() < 2) l%s.append(#) else l%s))", x, v, v, v, v, v)
		})
	case "Map":
		k := g.name("k")
		return fmt.Sprintf("Set(%s, %s).mapBy(%s => (if (%s.keys().contains(%s)) %s else %s))", g.literal(t.args[0]), g.literal(t.args[0]), k, x, k,
			g.few(t.args[1], x+".get("+k+")"), g.few(t.args[1], g.literal(t.args[1])))
	case "tup":
		var out []string
		for i, a := range t.args {
			out = append(out, g.few(a, fmt.Sprintf("%s._%d", x, i+1)))
		}
		return "(" + strings.Join(out, ", ") + ")"
	case "rec":
		var out []string
		for i, a := range t.args {
			out = append(out, t.names[i]+": "+g.few(a, x+"."+t.names[i]))
		}
		return "{ " + strings.Join(out, ", ") + " }"
	case "sum":
		if t.name == "Opt" {
			return inner(t.args[0], func(v string) string { return fmt.Sprintf("(match %s { | Some(%s) => Some(#) | None => None })", x, v) })
		}
		s := sums[slices.IndexFunc(sums, func(s sum) bool { return s.name == t.name })]
		var cases []string
		for i, n := range s.variants {
			if s.has[i] == nil {
				cases = append(cases, n+" => "+n)
			} else {
				cases = append(cases, inner(s.has[i], func(v string) string { return fmt.Sprintf("%s(%s) => %s(#)", n, v, n) }))
			}
		}
		return "(match " + x + " { | " + strings.Join(cases, " | ") + " })"
	}
	panic("no few values of " + t.String())
}

// stateType returns a type for a variable of a model.
func (g *generator) stateType() *typ {
	for {
		t := g.typ(1)
		switch t.kind {
		case "Map":
			if t.args[1].kind == "sum" || t.args[1].kind == "Map" {
				continue
			}
		case "Set", "List":
			if t.args[0].kind == "sum" && t.args[0].name != "Color" {
				continue
			}
		case "tup", "rec":
			if len(t.args) > 2 {
				continue
			}
		}
		return t
	}
}

// changed writes a value that is close to the old one of a variable, or nothing.
func (m *machine) changed(v variable) string {
	switch t := v.of; t.kind {
	case "int":
		return "(" + v.name + pick(m.generator, []string{" + 1)", " - 1)"})
	case "bool":
		return "not(" + v.name + ")"
	case "Set":
		return v.name + pick(m.generator, []string{".union(", ".exclude("}) + "Set(" + m.literal(t.args[0]) + "))"
	case "List":
		return v.name + ".append(" + m.literal(t.args[0]) + ")"
	case "Map":
		return v.name + ".put(" + m.literal(t.args[0]) + ", " + m.literal(t.args[1]) + ")"
	case "rec":
		return "{ ..." + v.name + ", " + t.names[0] + ": " + m.literal(t.args[0]) + " }"
	}
	return ""
}

// step writes an action that sets the variables.
func (m *machine) step(vars []variable, depth int) string {
	list := func(open string, parts ...string) string {
		m.Shuffle(len(parts), func(i, j int) { parts[i], parts[j] = parts[j], parts[i] })
		return open + " { " + strings.Join(parts, ", ") + " }"
	}
	all := len(vars) == len(m.vars)
	set := func() string {
		var parts []string
		for _, v := range vars {
			// Without a new value now and then, most models would have only a few states.
			e := m.expr(v.of, max(depth, 1))
			if e == v.name || m.IntN(3) == 0 {
				e = m.literal(v.of)
			}
			if c := m.changed(v); c != "" && m.IntN(3) == 0 {
				e = c
			}
			for _, o := range slices.Backward(m.scope) {
				if !o.state && same(o.of, v.of) && m.IntN(2) == 0 {
					e = o.name
				}
			}
			e = m.norms[v.name] + "(" + e + ")"
			switch m.IntN(6) {
			case 0:
				e = v.name
			case 1:
				parts = append(parts, "assign("+v.name+", "+e+")")
				continue
			}
			parts = append(parts, v.name+"' = "+e)
		}
		if len(parts) == 1 {
			return "(" + parts[0] + ")"
		}
		return list("all", parts...)
	}
	m.at = Use{Outer: "action"}
	if depth <= 0 {
		return set()
	}
	for {
		switch m.IntN(16) {
		case 0:
			return set()
		case 1, 2:
			if m.certain {
				continue
			}
			return list("any", m.step(vars, depth-1), m.step(vars, depth-1))
		case 3, 4:
			return list("all", m.condition(depth-1), m.step(vars, depth-1))
		case 5, 6:
			if len(vars) < 2 {
				continue
			}
			i := 1 + m.IntN(len(vars)-1)
			return list("all", m.step(vars[:i], depth-1), m.step(vars[i:], depth-1))
		case 7:
			return "(if (" + m.expr(boolType, depth-1) + ") " + m.step(vars, depth-1) + " else " + m.step(vars, depth-1) + ")"
		case 8:
			t := m.typ(0)
			x := m.name("x")
			value := m.expr(&typ{kind: "sum", name: "Opt", args: []*typ{t}}, depth-1)
			some := m.with(x, t, func() string { return m.step(vars, depth-1) })
			return "(match " + value + " { | Some(" + x + ") => " + some + " | None => " + m.step(vars, depth-1) + " })"
		case 9, 10:
			if m.certain {
				continue
			}
			return m.choose(func() string { return m.step(vars, depth-1) }, depth)
		case 11:
			t := m.typ(1)
			x := m.name("v")
			value := m.expr(t, depth-1)
			return "{ val " + x + " = " + value + "; " + m.with(x, t, func() string { return m.step(vars, depth-1) }) + " }"
		case 12:
			a := m.name("a")
			if m.IntN(2) == 0 {
				return "{ action " + a + " = " + m.step(vars, depth-1) + "; " + a + " }"
			}
			t := m.typ(0)
			x := m.name("x")
			body := m.with(x, t, func() string { return m.step(vars, depth-1) })
			return "{ action " + a + "(" + x + ") = " + body + "; " + a + "(" + m.expr(t, depth-1) + ") }"
		case 13:
			if !all || len(m.steps) == 0 {
				continue
			}
			d := pick(m.generator, m.steps)
			var args []string
			for _, t := range d.params {
				args = append(args, m.expr(t, depth-1))
			}
			if len(args) == 0 {
				return d.name
			}
			return d.name + "(" + strings.Join(args, ", ") + ")"
		case 14, 15:
			if !m.Passed || m.inPassed > 0 {
				continue
			}
			return m.passed(vars, depth)
		}
	}
}

// passed writes a call of a definition with an action as its argument.
func (m *machine) passed(vars []variable, depth int) string {
	m.inPassed++
	defer func() { m.inPassed-- }()
	switch m.IntN(5) {
	case 0:
		return "guarded(" + m.expr(boolType, depth-1) + ", " + m.step(vars, depth-1) + ")"
	case 1:
		return "asItIs(" + m.step(vars, depth-1) + ")"
	case 2:
		if m.certain {
			return "asItIs(" + m.step(vars, depth-1) + ")"
		}
		return "either(" + m.step(vars, depth-1) + ", " + m.step(vars, depth-1) + ")"
	}
	t := m.typ(0)
	x := m.name("x")
	arg := m.expr(t, depth-1)
	set := "Set(" + m.literal(t) + ", " + m.literal(t) + ")"
	m.inOperator++
	defer func() { m.inOperator-- }()
	body := m.with(x, t, func() string { return m.step(vars, depth-1) })
	if m.certain || m.IntN(2) == 0 {
		return "doWith(" + x + " => " + body + ", " + arg + ")"
	}
	return "chosen(" + set + ", " + x + " => " + body + ")"
}

// with writes something in which a name has a value.
func (m *machine) with(name string, t *typ, write func() string) string {
	n := len(m.scope)
	m.scope = append(m.scope, variable{name: name, of: t})
	defer func() { m.scope = m.scope[:n] }()
	return write()
}

// choose writes a nondet.
func (m *machine) choose(write func() string, depth int) string {
	t := m.typ(0)
	if v := pick(m.generator, m.vars); m.IntN(2) == 0 {
		t = v.of
	}
	set := pick(m.generator, []string{
		"Set(" + m.literal(t) + ", " + m.literal(t) + ", " + m.literal(t) + ")",
		"Set(" + m.literal(t) + ", " + m.literal(t) + ")",
		m.expr(&typ{kind: "Set", args: []*typ{t}}, 1),
		m.expr(&typ{kind: "Set", args: []*typ{t}}, 1) + ".union(Set(" + m.literal(t) + "))",
	})
	x := m.name("e")
	form := pick(m.generator, []string{"{ nondet %s = %s.oneOf(); %s }", "{ nondet %s = oneOf(%s); %s }"})
	return fmt.Sprintf(form, x, set, m.with(x, t, write))
}

// condition writes a part of an action that sets nothing.
func (m *machine) condition(depth int) string {
	if m.certain || depth <= 0 || m.IntN(3) > 0 {
		m.at = Use{Outer: "condition"}
		if m.inTest {
			return m.probable(depth)
		}
		if e := m.expr(boolType, depth); m.IntN(3) == 0 {
			return e
		} else {
			// Most conditions are false otherwise.
			return "(" + e + " or " + m.expr(boolType, 0) + ")"
		}
	}
	switch m.IntN(4) {
	case 0:
		return "any { " + m.condition(depth-1) + ", " + m.condition(depth-1) + " }"
	case 1:
		return "all { " + m.condition(depth-1) + ", " + m.condition(depth-1) + " }"
	case 2:
		return "(if (" + m.expr(boolType, depth-1) + ") " + m.condition(depth-1) + " else " + m.condition(depth-1) + ")"
	}
	return m.choose(func() string { return m.condition(depth - 1) }, depth)
}

// probable writes a condition that is true most of the time.
func (m *machine) probable(depth int) string {
	e := m.expr(boolType, depth)
	switch m.IntN(10) {
	case 0:
		return e
	case 1:
		return "(" + e + ").implies(" + m.expr(boolType, 0) + ")"
	case 2, 3, 4, 5:
		return "(true or " + e + ")"
	}
	return "(" + e + " or true)"
}

// test writes a run. Each of its steps is certain.
func (m *machine) test(depth int) string {
	m.certain, m.inTest = true, true
	defer func() { m.certain, m.inTest = false, false }()
	text := "init"
	for range 1 + m.IntN(4) {
		switch m.IntN(8) {
		case 0:
			i := m.name("i")
			text += fmt.Sprintf(".then(%d.reps(%s => %s))", 1+m.IntN(3), i, m.with(i, intType, func() string { return m.step(m.vars, depth) }))
		case 1:
			m.at = Use{Outer: "expect"}
			text += ".expect(" + m.probable(depth) + ")"
		case 2:
			text += ".then(" + m.step(m.vars, depth) + ".then(" + m.step(m.vars, depth) + "))"
		default:
			text += ".then(" + m.step(m.vars, depth) + ")"
		}
	}
	m.at = Use{Outer: "expect"}
	switch m.IntN(6) {
	case 0:
		return text + ".then(" + m.step(m.vars, depth) + ".fail())"
	case 1:
		return text + ".then(all { assert(" + m.probable(depth) + "), " + m.step(m.vars, 0) + " })"
	}
	return text + ".expect(" + m.probable(depth) + ")"
}

const actionHelpers = `  action guarded(c, a) = all { c, a }
  action asItIs(a) = a
  action either(a, b) = any { a, b }
  action doWith(f, x) = f(x)
  action chosen(from: Set[a], f: (a) => bool): bool = { nondet e = from.oneOf(); f(e) }
`

// NewModel writes a state machine with invariants and tests. The modules, instances and files are different each time.
func NewModel(seed uint64, o Options) *Model {
	g := newGenerator(seed)
	g.translatable, g.nested = o.Translatable, o.Nested
	m := &machine{generator: g, Options: o, norms: map[string]string{}}
	out := &Model{Files: map[string]string{}, Uses: g.uses}
	layout := g.IntN(6)
	constants := layout > 1

	var body strings.Builder
	var overrides []string
	if constants {
		for range 1 + g.IntN(3) {
			c := variable{name: g.name("N"), of: g.typ(1)}
			fmt.Fprintf(&body, "  const %s: %v\n", c.name, c.of)
			overrides = append(overrides, c.name+" = "+g.literal(c.of))
			g.scope = append(g.scope, c)
		}
	}
	for range 2 + g.IntN(2) {
		v := variable{name: g.name("s"), of: g.stateType(), state: true}
		m.vars = append(m.vars, v)
		m.norms[v.name] = g.name("few")
		x := g.name("x")
		fmt.Fprintf(&body, "  var %s: %v\n  pure def %s(%s: %v): %v = %s\n", v.name, v.of, m.norms[v.name], x, v.of, v.of, g.few(v.of, x))
	}
	g.scope = append(g.scope, m.vars...)
	for range 4 {
		body.WriteString(g.define(o.Depth - 1))
	}
	if o.Nested {
		body.WriteString(g.layers(4))
	}
	var sets []string
	for _, v := range m.vars {
		sets = append(sets, fmt.Sprintf("%s' = %s(%s)", v.name, m.norms[v.name], g.literal(v.of)))
	}
	// The initial state must not read a variable.
	start := "all { " + strings.Join(sets, ", ") + " }"
	if o.Tests == 0 {
		v := pick(g, m.vars)
		start = fmt.Sprintf("{ nondet first = Set(%s, %s).oneOf(); all { %s } }", g.literal(v.of), g.literal(v.of), strings.Replace(strings.Join(sets, ", "),
			fmt.Sprintf("%s' = %s(", v.name, m.norms[v.name]), fmt.Sprintf("%s' = %s(if (true) first else ", v.name, m.norms[v.name]), 1))
	}
	fmt.Fprintf(&body, "  action init = %s\n", start)
	g.fails = o.Fails
	for range 2 {
		m.certain = true
		d := &definition{name: g.name("act")}
		n := len(g.scope)
		var params []string
		for range g.IntN(3) {
			t := g.typ(1)
			x := g.name("p")
			d.params = append(d.params, t)
			params = append(params, x+": "+t.String())
			g.scope = append(g.scope, variable{name: x, of: t})
		}
		head := d.name
		if len(params) > 0 {
			head += "(" + strings.Join(params, ", ") + ")"
		}
		fmt.Fprintf(&body, "  action %s: bool = %s\n", head, m.step(m.vars, o.Depth-1))
		g.scope = g.scope[:n]
		m.steps = append(m.steps, d)
		m.certain = false
	}
	var ways []string
	for range 3 + g.IntN(4) {
		ways = append(ways, m.step(m.vars, o.Depth))
	}
	if o.Nested {
		// Call the layers in a condition.
		d := g.defs[len(g.defs)-1]
		var args []string
		for _, t := range d.params {
			g.at = Use{Outer: "condition"}
			if t.kind == "oper" {
				args = append(args, g.lambda(t, func(t *typ) string { return g.expr(t, 1) }))
			} else {
				args = append(args, g.expr(t, 1))
			}
		}
		ways = append(ways, fmt.Sprintf("all { %s(%s) != %s, %s }", d.name, strings.Join(args, ", "), g.literal(d.result), m.step(m.vars, 0)))
	}
	fmt.Fprintf(&body, "  action step = any { %s }\n", strings.Join(ways, ", "))
	names := []string{"init", "step"}
	for i := range 3 {
		name := fmt.Sprintf("inv%d", i)
		names = append(names, name)
		out.Invariants = append(out.Invariants, name)
		g.at = Use{Outer: "invariant"}
		fmt.Fprintf(&body, "  %s %s = %s\n", pick(g, []string{"val", "invariant"}), name, g.expr(boolType, o.Depth))
	}
	for i := range o.Tests {
		name := fmt.Sprintf("t%dTest", i)
		names = append(names, name)
		out.Tests = append(out.Tests, name)
		fmt.Fprintf(&body, "  run %s = %s\n", name, m.test(o.Depth-1))
	}

	base := prelude + actionHelpers + sumTypes()
	instance := "machine(" + strings.Join(overrides, ", ") + ")"
	module := func(name, body string) string { return g.finish("module " + name + " {\n" + body + "}\n") }
	switch layout {
	case 0:
		out.Files["main.qnt"] = module("main", base+body.String())
	case 1:
		out.Files["main.qnt"] = module("base", base) + module("main", "  import base.*\n"+body.String())
	case 2:
		out.Files["main.qnt"] = module("base", base) + module("machine", "  import base.*\n"+body.String()) + module("main", "  import base.*\n  import "+instance+".*\n")
	case 3:
		out.Files["base.qnt"] = module("base", base)
		out.Files["main.qnt"] = module("machine", "  import base.* from \"./base\"\n"+body.String()) + module("main", "  import base.* from \"./base\"\n  import "+instance+".*\n")
	default:
		// The definitions of main are other names for those of the instance.
		alias := "  import " + instance + " as M\n"
		for _, n := range names {
			qualifier := "val"
			if n == "init" || n == "step" {
				qualifier = "action"
			} else if strings.HasSuffix(n, "Test") {
				qualifier = "run"
			}
			alias += fmt.Sprintf("  %s %s = M::%s\n", qualifier, n, n)
		}
		if layout == 4 {
			out.Files["main.qnt"] = module("base", base) + module("machine", "  import base.*\n"+body.String()) + module("main", "  import base.*\n"+alias)
		} else {
			out.Files["machine.qnt"] = module("base", base) + module("machine", "  import base.*\n"+body.String())
			out.Files["main.qnt"] = module("main", "  import base.* from \"./machine\"\n"+strings.Replace(alias, " as M\n", " as M from \"./machine\"\n", 1))
		}
	}
	return out
}
