package lower_test

import (
	"fmt"
	"maps"
	"math/rand/v2"
	"strings"
	"testing"
)

// An action term is written as text, and expanded at the same time: the calls in it are replaced by what they stand for.
// Checking the expanded text needs no parameters, so it shows whether those are handled in the right way.

// termType is the type of a term: an action, an operator for actions, an operator for those, and so on.
type termType string

const (
	action termType = "bool"
	oper   termType = "(bool) => bool"
	higher termType = "((bool) => bool) => bool"
	third  termType = "(((bool) => bool) => bool) => bool"
)

// argument is the type of the parameter of an operator.
var argument = map[termType]termType{oper: action, higher: oper, third: higher}

type variable struct {
	name string
	t    termType
}

// value is an expanded action, or a function of values.
type value struct {
	text string
	f    func(value) value
}

// term is a text and its value for the values of the variables in it.
type term struct {
	text string
	eval func(env map[string]value) value
}

type definition struct {
	name   string
	params []variable
	body   term
}

type generator struct {
	*rand.Rand
	defs  []definition
	names int
	// steps limits the size of the expanded text.
	steps int
}

func pick[T any](g *generator, from []T) T { return from[g.IntN(len(from))] }

func (g *generator) variables(scope []variable, t termType) (out []term) {
	for _, v := range scope {
		if v.t == t {
			out = append(out, term{v.name, func(env map[string]value) value { return env[v.name] }})
		}
	}
	return out
}

func (g *generator) operator(scope []variable, t termType, depth int) term {
	if vs := g.variables(scope, t); len(vs) > 0 && (depth <= 0 || g.IntN(2) == 0) {
		return pick(g, vs)
	}
	g.names++
	p := variable{fmt.Sprintf("p%d", g.names), argument[t]}
	body := g.action(append(scope[:len(scope):len(scope)], p), depth-1)
	return term{p.name + " => " + body.text, func(env map[string]value) value {
		return value{f: func(arg value) value {
			inner := maps.Clone(env)
			inner[p.name] = arg
			return body.eval(inner)
		}}
	}}
}

func (g *generator) term(scope []variable, t termType, depth int) term {
	if t == action {
		return g.action(scope, depth)
	}
	return g.operator(scope, t, depth)
}

func (g *generator) action(scope []variable, depth int) term {
	plain := func(text string) term { return term{text, func(map[string]value) value { return value{text: text} }} }
	choices := []func() term{
		func() term { return plain(pick(g, []string{"x", "y", "z"}) + "' = 1") },
		func() term { return plain("x > 0") },
	}
	add := func(weight int, f func() term) {
		for range weight {
			choices = append(choices, f)
		}
	}
	if vs := g.variables(scope, action); len(vs) > 0 {
		add(3, func() term { return pick(g, vs) })
	}
	if depth > 0 {
		add(3, func() term {
			op, a, b := pick(g, []string{"all", "all", "any"}), g.action(scope, depth-1), g.action(scope, depth-1)
			return term{fmt.Sprintf("%s { %s, %s }", op, a.text, b.text), func(env map[string]value) value {
				g.steps++
				if g.steps > 500 {
					return value{text: "true"}
				}
				return value{text: fmt.Sprintf("%s { %s, %s }", op, a.eval(env).text, b.eval(env).text)}
			}}
		})
		for _, t := range []termType{oper, higher, third} {
			if vs := g.variables(scope, t); len(vs) > 0 {
				add(5, func() term {
					f, a := pick(g, vs), g.term(scope, argument[t], depth-1)
					return term{fmt.Sprintf("%s(%s)", f.text, a.text), func(env map[string]value) value { return f.eval(env).f(a.eval(env)) }}
				})
			}
		}
		if len(g.defs) > 0 {
			add(6, func() term {
				d := pick(g, g.defs)
				var texts []string
				var args []term
				for _, p := range d.params {
					a := g.term(scope, p.t, depth-1)
					texts, args = append(texts, a.text), append(args, a)
				}
				return term{fmt.Sprintf("%s(%s)", d.name, strings.Join(texts, ", ")), func(env map[string]value) value {
					inner := map[string]value{}
					for i, p := range d.params {
						inner[p.name] = args[i].eval(env)
					}
					return d.body.eval(inner)
				}}
			})
		}
	}
	return pick(g, choices)()
}

// TestExpandedCalls checks that a spec is refused if it is wrong with all calls written out.
func TestExpandedCalls(t *testing.T) {
	const vars = "module m {\nvar x: int\nvar y: int\nvar z: int\n"
	accepted, refused := 0, 0
	for seed := range uint64(8000) {
		g := &generator{Rand: rand.New(rand.NewPCG(seed, 0))}
		var text strings.Builder
		text.WriteString(vars)
		if seed%2 == 0 {
			// Passing on an operator in a lambda is what makes parameters meet themselves.
			text.WriteString("action wrap(k: ((bool) => bool) => bool, g: (bool) => bool): bool = k(v => g(v))\n")
			g.defs = append(g.defs, definition{"wrap", []variable{{"k", higher}, {"g", oper}}, term{"", func(env map[string]value) value {
				return env["k"].f(value{f: env["g"].f})
			}}})
		}
		for i := range 2 + g.IntN(3) {
			d := definition{name: fmt.Sprintf("d%d", i)}
			var params []string
			for j := range 1 + g.IntN(3) {
				p := variable{fmt.Sprintf("a%d_%d", i, j), pick(g, []termType{action, oper, higher, higher, third})}
				d.params = append(d.params, p)
				params = append(params, p.name+": "+string(p.t))
			}
			d.body = g.action(d.params, 1+g.IntN(4))
			g.defs = append(g.defs, d)
			fmt.Fprintf(&text, "action %s(%s): bool = %s\n", d.name, strings.Join(params, ", "), d.body.text)
		}
		s := g.action(nil, 2+g.IntN(3))
		expanded := s.eval(map[string]value{}).text
		if g.steps > 500 {
			continue
		}
		fmt.Fprintf(&text, "action s = %s\n}\n", s.text)
		if want := check(t, load(t, vars+"action s = "+expanded+"\n}\n")); want == "" {
			accepted++
		} else if got := check(t, load(t, text.String())); got == "" {
			t.Fatalf("%s\nis accepted. It stands for %s\n%s", text.String(), expanded, want)
		} else {
			refused++
		}
	}
	if accepted < 1000 || refused < 1000 {
		t.Errorf("%d right and %d wrong specs, want more", accepted, refused)
	}
}
