package conformance

import (
	"bytes"
	"encoding/json"
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/effects"
	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/types"
)

// SameProgram compares two programs from certain definitions on. It returns an error if they
// are not the same but for their names. Each variable of one program must always stand for the
// same variable of the other. A definition can have several copies in one of them, if all have
// the same body.
func SameProgram(a, b *ir.Spec, from [][2]string) error {
	c := &comparison{a: program(a), b: program(b), ab: map[string]string{}, ba: map[string]string{}, seen: map[[2]string]bool{}}
	for _, p := range from {
		if err := c.global(p[0], p[1]); err != nil {
			return err
		}
	}
	for len(c.todo) > 0 {
		p := c.todo[0]
		c.todo = c.todo[1:]
		if err := c.expr(c.a.defs[p[0]].Expr, c.b.defs[p[1]].Expr); err != nil {
			return fmt.Errorf("%s: %w", p[0], err)
		}
	}
	return nil
}

type definitions struct {
	defs map[string]*ir.Def
	vars []string
}

func program(s *ir.Spec) definitions {
	d := definitions{map[string]*ir.Def{}, s.Vars}
	for _, def := range s.Defs {
		d.defs[def.Name] = def
	}
	return d
}

type comparison struct {
	a, b definitions
	// ab and ba have the variables, and seen the pairs of definitions.
	ab, ba map[string]string
	seen   map[[2]string]bool
	todo   [][2]string
	// locals has the names in the current expression, with the innermost last.
	locals [][2]string
}

func (c *comparison) global(a, b string) error {
	da, db := c.a.defs[a], c.b.defs[b]
	va, vb := slices.Contains(c.a.vars, a), slices.Contains(c.b.vars, b)
	switch {
	case va != vb || (da == nil) != (db == nil):
		return fmt.Errorf("%s and %s are not of the same kind", a, b)
	case va:
		if old, ok := c.ab[a]; ok && old != b {
			return fmt.Errorf("%s is %s and also %s", a, old, b)
		}
		if old, ok := c.ba[b]; ok && old != a {
			return fmt.Errorf("%s is %s and also %s", b, old, a)
		}
		c.ab[a], c.ba[b] = b, a
	case da != nil:
		if p := [2]string{a, b}; !c.seen[p] {
			c.seen[p] = true
			c.todo = append(c.todo, p)
		}
	case a != b:
		return fmt.Errorf("got %s, want %s", a, b)
	}
	return nil
}

func (c *comparison) name(a, b string) error {
	for _, l := range slices.Backward(c.locals) {
		if l[0] == a || l[1] == b {
			if l != [2]string{a, b} {
				return fmt.Errorf("got the local name %s, want %s", a, b)
			}
			return nil
		}
	}
	return c.global(a, b)
}

func (c *comparison) expr(a, b *ir.Expr) error {
	if a.Kind != b.Kind || len(a.Args) != len(b.Args) || len(a.Params) != len(b.Params) {
		return fmt.Errorf("got %s, want %s", show(a), show(b))
	}
	defer func(n int) { c.locals = c.locals[:n] }(len(c.locals))
	switch a.Kind {
	case "name":
		return c.name(a.Name, b.Name)
	case "app":
		if err := c.name(a.Opcode, b.Opcode); err != nil {
			return err
		}
		for i := range a.Args {
			if err := c.expr(a.Args[i], b.Args[i]); err != nil {
				return err
			}
		}
		return nil
	case "lambda":
		for i := range a.Params {
			c.locals = append(c.locals, [2]string{a.Params[i].Name, b.Params[i].Name})
		}
		return c.expr(a.Expr, b.Expr)
	case "let":
		if a.Opdef.Qualifier != b.Opdef.Qualifier {
			return fmt.Errorf("%s is %s, want %s", a.Opdef.Name, a.Opdef.Qualifier, b.Opdef.Qualifier)
		}
		if err := c.expr(a.Opdef.Expr, b.Opdef.Expr); err != nil {
			return err
		}
		c.locals = append(c.locals, [2]string{a.Opdef.Name, b.Opdef.Name})
		return c.expr(a.Expr, b.Expr)
	}
	// A large integer would lose digits as a decoded value.
	if a.Kind == "int" {
		if !bytes.Equal(bytes.TrimSpace(a.Value), bytes.TrimSpace(b.Value)) {
			return fmt.Errorf("got %s, want %s", a.Value, b.Value)
		}
		return nil
	}
	var x, y any
	if json.Unmarshal(a.Value, &x) != nil || json.Unmarshal(b.Value, &y) != nil || x != y {
		return fmt.Errorf("got %s, want %s", a.Value, b.Value)
	}
	return nil
}

func show(e *ir.Expr) string { return e.Kind + " " + e.Name + e.Opcode }

// FromSource checks the types and effects of a module, makes a program of it, as quint compile does, and compares the two. It returns the
// program and the names of init, step and the properties in it.
func FromSource(p *resolve.Program, main string, compiled *ir.Spec, init, step string, properties []string) (*ir.Spec, []string, error) {
	m, err := p.Main(main)
	if err != nil {
		return nil, nil, err
	}
	if p, err = p.With(m, []string{init, step}, properties); err != nil {
		return nil, nil, err
	}
	info, err := types.Check(p)
	if err != nil {
		return nil, nil, err
	}
	if err := effects.Check(p, info); err != nil {
		return nil, nil, err
	}
	got, names, err := p.Flatten()
	if err != nil {
		return nil, nil, err
	}
	from := [][2]string{{names[0], init}, {names[1], step}}
	for _, d := range compiled.Defs {
		if i := slices.Index([]string{"q::init", "q::step"}, d.Name); i >= 0 {
			from[i][1] = d.Expr.Name
		}
	}
	for i, name := range properties {
		full, err := compiled.Given(name)
		if err != nil {
			return nil, nil, err
		}
		from = append(from, [2]string{names[i+2], full})
	}
	if a, b := slices.Sorted(slices.Values(got.Vars)), slices.Sorted(slices.Values(compiled.Vars)); !slices.Equal(a, b) {
		return nil, nil, fmt.Errorf("got the variables %q, want %q", a, b)
	}
	return got, names, SameProgram(got, compiled, from)
}
