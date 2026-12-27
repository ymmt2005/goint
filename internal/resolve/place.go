package resolve

import (
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// copies are the modules of the program, or of one instance. In both, each module exists
// once.
type copies struct {
	// name is empty for the program.
	name      string
	prefixes  map[*Module]string
	constants map[*syntax.Decl]constant
	instances map[*syntax.Decl]*copies
	// from is the place of the declaration that makes the instance. It is not there for the program.
	from *Place
	inst *syntax.Decl
}

// newCopies returns the copies for a module, which has the name as its prefix.
func newCopies(name string, m *Module, from *Place, inst *syntax.Decl) *copies {
	return &copies{
		from: from, inst: inst,
		name:      name,
		prefixes:  map[*Module]string{m: name},
		constants: map[*syntax.Decl]constant{},
		instances: map[*syntax.Decl]*copies{},
	}
}

// constant is the value of a constant, and where its names have their meaning.
type constant struct {
	expr *syntax.Expr
	at   Place
}

// Place is a module in a certain copy: every instance has its own.
type Place struct {
	in     *copies
	module *Module
}

// Follow returns the place that a name in another place leads to.
func (p *Program) Follow(at Place, ref *Ref) Place {
	for _, h := range ref.hops {
		at = p.enter(Place{at.in, at.in.known(h.owner, at.module, h.prefix)}, h.inst)
	}
	return Place{at.in, at.in.known(ref.module, at.module, ref.prefix)}
}

// known gives a module its prefix, if it has none yet: that of the module which refers to it
// together with that of the import.
func (c *copies) known(m, from *Module, prefix string) *Module {
	if _, ok := c.prefixes[m]; !ok {
		c.prefixes[m] = join(c.prefixes[from], prefix)
	}
	return m
}

// enter returns the main module of an instance.
func (p *Program) enter(at Place, d *syntax.Decl) Place {
	m := p.byName[d.Module]
	if c := at.in.instances[d]; c != nil {
		return Place{c, m}
	}
	name := d.As
	if name == "" {
		name = d.Module
	}
	name = join(at.in.prefixes[at.module], at.module.Name, name)
	c := newCopies(name, m, &at, d)
	at.in.instances[d] = c
	for i, o := range d.Overrides {
		ref := p.constants[d][i]
		c := p.Follow(Place{c, m}, ref).in
		if _, ok := c.constants[ref.Decl]; !ok {
			c.constants[ref.Decl] = constant{o.Expr, at}
		}
	}
	return Place{c, m}
}

// Root returns the place of a module that is a program by itself.
func (p *Program) Root(m *Module) Place { return Place{newCopies("", m, nil, nil), m} }

// MainPlace returns the place of the module that With got.
func (p *Program) MainPlace() Place { return p.Root(p.main) }

// Copy tells the copies apart. Two places with the same one share the variables of a module.
func (at Place) Copy() any { return at.in }

// Module returns the module.
func (at Place) Module() *Module { return at.module }

// Name returns the name of a definition of the module, as Quint has it in a trace.
func (at Place) Name(name string) string { return join(at.in.prefixes[at.module], name) }

// Short returns the name of a definition of the module with the names that the spec gives to the instances around it.
func (at Place) Short(name string) string {
	for c := at.in; c.from != nil; c = c.from.in {
		if c.inst.As != "" {
			name = join(c.inst.As, name)
		}
	}
	return name
}

// Instance returns the name of the instance, or nothing for the program.
func (at Place) Instance() string { return at.in.name }

// Constant returns the value of a constant of the module, and where its names have their meaning. It is nil if nothing sets the constant.
func (at Place) Constant(d *syntax.Decl) (*syntax.Expr, Place) {
	c, ok := at.in.constants[d]
	if !ok {
		return nil, Place{}
	}
	return c.expr, c.at
}

// Move returns the place in the program which a place has that belongs to the Root of a module, if the module is at to.
func (p *Program) Move(at, to Place) Place {
	if at.in.from == nil {
		return Place{to.in, to.in.known(at.module, to.module, at.in.prefixes[at.module])}
	}
	from := p.Move(*at.in.from, to)
	in := p.enter(from, at.in.inst)
	// All prefixes of an instance start with its name.
	prefix := strings.TrimPrefix(strings.TrimPrefix(at.in.prefixes[at.module], at.in.name), "::")
	return Place{in.in, in.in.known(at.module, in.module, prefix)}
}
