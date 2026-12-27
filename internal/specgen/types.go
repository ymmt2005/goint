package specgen

import (
	"fmt"
	"slices"
	"strings"
)

// typ is a type of Quint. Its text is the one in a spec.
type typ struct {
	// kind is int, bool, str, Set, List, Map, tup, rec or sum, var for a variable in a pattern, or oper for an operator.
	kind string
	// args are the parts. For an operator, the last one is the result.
	args []*typ
	// names are the names of the fields of a record.
	names []string
	// name is the name of a sum type or a variable.
	name string
}

func (t *typ) String() string {
	parts := func(ts []*typ) string {
		var out []string
		for _, a := range ts {
			out = append(out, a.String())
		}
		return strings.Join(out, ", ")
	}
	switch t.kind {
	case "Set", "List":
		return t.kind + "[" + parts(t.args) + "]"
	case "Map":
		return "(" + t.args[0].String() + " -> " + t.args[1].String() + ")"
	case "tup":
		return "(" + parts(t.args) + ")"
	case "rec":
		var out []string
		for i, a := range t.args {
			out = append(out, t.names[i]+": "+a.String())
		}
		return "{ " + strings.Join(out, ", ") + " }"
	case "sum":
		if len(t.args) > 0 {
			return t.name + "[" + parts(t.args) + "]"
		}
		return t.name
	case "var":
		return t.name
	case "oper":
		n := len(t.args) - 1
		return "((" + parts(t.args[:n]) + ") => " + t.args[n].String() + ")"
	}
	return t.kind
}

func same(a, b *typ) bool {
	return a.kind == b.kind && a.name == b.name && slices.Equal(a.names, b.names) && slices.EqualFunc(a.args, b.args, same)
}

// binding has the types of the variables of a pattern.
type binding map[string]*typ

// match finds the variables that make a type of a pattern.
func match(p, t *typ, b binding) bool {
	if p.kind == "var" {
		if old := b[p.name]; old != nil {
			return same(old, t)
		}
		b[p.name] = t
		return true
	}
	return p.kind == t.kind && p.name == t.name && slices.Equal(p.names, t.names) &&
		slices.EqualFunc(p.args, t.args, func(p, t *typ) bool { return match(p, t, b) })
}

// put replaces the variables in a pattern. fill gives a type to one that has none.
func (b binding) put(p *typ, fill func() *typ) *typ {
	if p.kind == "var" {
		if b[p.name] == nil {
			b[p.name] = fill()
		}
		return b[p.name]
	}
	if len(p.args) == 0 {
		return p
	}
	out := *p
	out.args = make([]*typ, len(p.args))
	for i, a := range p.args {
		out.args[i] = b.put(a, fill)
	}
	return &out
}

// parse reads a pattern. It knows what the tables need: int, Set[a], Map[a, b], (a, b) and (a, b) => c. A single letter is a variable.
func parse(s string) *typ {
	p := &parser{s: strings.ReplaceAll(s, " ", "")}
	t := p.typ()
	if p.s != "" {
		panic(fmt.Sprintf("%q is left of the type %q", p.s, s))
	}
	return t
}

type parser struct{ s string }

func (p *parser) eat(s string) bool {
	rest, ok := strings.CutPrefix(p.s, s)
	if ok {
		p.s = rest
	}
	return ok
}

func (p *parser) list(end string) (out []*typ) {
	for !p.eat(end) {
		out = append(out, p.typ())
		p.eat(",")
	}
	return out
}

func (p *parser) typ() *typ {
	if p.eat("(") {
		args := p.list(")")
		if p.eat("=>") {
			return &typ{kind: "oper", args: append(args, p.typ())}
		}
		return &typ{kind: "tup", args: args}
	}
	n := strings.IndexFunc(p.s, func(r rune) bool { return !strings.ContainsRune("abcdefghijklmnopqrstuvwxyzSLMO", r) })
	if n < 0 {
		n = len(p.s)
	}
	word := p.s[:n]
	p.s = p.s[n:]
	if p.eat("[") {
		if args := p.list("]"); word == "Opt" {
			return &typ{kind: "sum", name: word, args: args}
		} else {
			return &typ{kind: word, args: args}
		}
	}
	if len(word) == 1 {
		return &typ{kind: "var", name: word}
	}
	return &typ{kind: word}
}

var (
	intType  = &typ{kind: "int"}
	boolType = &typ{kind: "bool"}
	strType  = &typ{kind: "str"}
)
