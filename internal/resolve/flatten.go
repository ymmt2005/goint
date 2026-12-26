package resolve

import (
	"encoding/json"
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/syntax"
)

// With returns a program for the check of a module. The conditions are the actions, which are the initial one and the
// step, and then the properties. They are in the language of Quint, with the names that the module can use. With does not
// change p.
func (p *Program) With(main *Module, actions, properties []string) (*Program, error) {
	own := *p
	own.Refs, own.Types = maps.Clone(p.Refs), maps.Clone(p.Types)
	own.uses, own.stateful = maps.Clone(p.uses), maps.Clone(p.stateful)
	own.main, own.Conditions = main, nil
	for i, text := range slices.Concat(actions, properties) {
		e, err := own.expression(main, text)
		if err != nil {
			return nil, err
		}
		c := Condition{e, i < len(actions)}
		// A value such as 1 > 2 allows no step, and then every invariant holds. Like Quint, goint only refuses the
		// name of one, and no longer expression.
		if ref := own.Refs[e]; c.Action && e.Kind == syntax.Name && ref != nil && Kind(ref.Decl) != "action" {
			return nil, syntax.Errors{{Span: e.Span, Code: "QNT501",
				Msg: fmt.Sprintf("%s %s is no action, so it cannot be the initial action or the step", Kind(ref.Decl), e.Name)}}
		}
		own.Conditions = append(own.Conditions, c)
	}
	return &own, nil
}

// Kind says what a declaration defines, in the words of the source.
func Kind(d *syntax.Decl) string {
	if d.Kind == syntax.OpDef {
		return Qualifier(d.Qualifier)
	}
	return string(d.Kind)
}

// Qualifier writes a qualifier as in the source.
func Qualifier(q string) string { return strings.Replace(q, "pure", "pure ", 1) }

// Flatten makes one program of the module that With got and all that it needs. For each condition, it
// returns the name of a definition in the program.
//
// The program has the names that Quint uses: m::x for what import M as m brings, and
// main::m::x if this is an instance.
func (p *Program) Flatten() (*ir.Spec, []string, error) {
	main := p.main
	fl := &flattener{
		p:       p,
		spec:    &ir.Spec{},
		names:   map[key]string{},
		added:   map[key]bool{},
		assumed: map[place]bool{},
		used:    map[string]bool{},
		locals:  map[any]string{},
		scope:   map[string]int{},
		tops:    map[string]bool{},
	}
	for _, m := range p.Modules {
		for _, d := range m.Decls {
			fl.tops[d.Name] = true
		}
	}
	world := newCopies("", main)
	at := place{world, main}
	// The main module has its names as they are.
	for _, d := range main.Decls {
		if isDefinition(d) {
			fl.names[key{world, d}] = d.Name
			fl.used[d.Name] = true
		}
	}

	var names []string
	for i, c := range p.Conditions {
		e := c.Expr
		if ref := p.Refs[e]; e.Kind == syntax.Name && ref != nil && ref.Decl.Kind == syntax.OpDef {
			names = append(names, fl.global(at, ref, e.Span))
			continue
		}
		name := fmt.Sprintf("q::expr%d", i)
		def := &ir.Def{Name: name, Qualifier: "def", Expr: fl.expr(at, e)}
		fl.spec.Defs = append(fl.spec.Defs, def)
		names = append(names, name)
	}
	fl.assumptions(at)
	if len(fl.errs) > 0 {
		return nil, nil, fl.errs
	}
	// The other definitions of the module can bring variables with them. What their constants
	// are does not matter.
	fl.rest = true
	for _, d := range main.Decls {
		if isDefinition(d) {
			fl.global(at, &Ref{Decl: d, module: main}, d.Span)
		}
	}
	return fl.spec, names, nil
}

func isDefinition(d *syntax.Decl) bool {
	return d.Kind == syntax.OpDef || d.Kind == syntax.Var || d.Kind == syntax.Const
}

// copies are the modules of the program, or of one instance. In both, each module exists
// once.
type copies struct {
	// name is empty for the program.
	name      string
	prefixes  map[*Module]string
	constants map[*syntax.Decl]constant
	instances map[*syntax.Decl]*copies
}

// newCopies returns the copies for a module, which has the name as its prefix.
func newCopies(name string, m *Module) *copies {
	return &copies{
		name:      name,
		prefixes:  map[*Module]string{m: name},
		constants: map[*syntax.Decl]constant{},
		instances: map[*syntax.Decl]*copies{},
	}
}

// constant is the value of a constant, and where its names have their meaning.
type constant struct {
	expr *syntax.Expr
	at   place
}

// place is a module in a certain copy.
type place struct {
	in     *copies
	module *Module
}

// key is a definition in a certain copy.
type key struct {
	in   *copies
	decl *syntax.Decl
}

type flattener struct {
	p     *Program
	spec  *ir.Spec
	names map[key]string
	used  map[string]bool
	added map[key]bool
	errs  syntax.Errors

	// assumed has the places whose assumptions are in the program.
	assumed map[place]bool
	// rest is true for what no expression needs.
	rest bool

	// locals has the names of what is defined inside expressions, by *syntax.Decl or
	// *syntax.Param.
	locals map[any]string
	// scope counts how often a name is defined around the current place.
	scope map[string]int
	// tops has the names of all definitions in modules.
	tops  map[string]bool
	count int
}

// follow returns the place that a name in another place leads to.
func (fl *flattener) follow(at place, ref *Ref) place {
	for _, h := range ref.hops {
		at = fl.enter(place{at.in, at.in.known(h.owner, at.module, h.prefix)}, h.inst)
	}
	return place{at.in, at.in.known(ref.module, at.module, ref.prefix)}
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
func (fl *flattener) enter(at place, d *syntax.Decl) place {
	m := fl.p.byName[d.Module]
	if c := at.in.instances[d]; c != nil {
		return place{c, m}
	}
	name := d.As
	if name == "" {
		name = d.Module
	}
	name = join(at.in.prefixes[at.module], at.module.Name, name)
	c := newCopies(name, m)
	at.in.instances[d] = c
	for i, o := range d.Overrides {
		ref := fl.p.constants[d][i]
		c := fl.follow(place{c, m}, ref).in
		if _, ok := c.constants[ref.Decl]; !ok {
			c.constants[ref.Decl] = constant{o.Expr, at}
		}
	}
	return place{c, m}
}

// global returns the name of a definition in the program, and adds the definition if it is
// not there yet.
func (fl *flattener) global(at place, ref *Ref, span syntax.Span) string {
	to := fl.follow(at, ref)
	d := ref.Decl
	if c, ok := to.in.constants[d]; ok && c.expr.Kind == syntax.Name && fl.p.isOperator(d.Type) {
		// The constant is another name of an operator.
		return fl.name(c.at, c.expr)
	}
	k := key{to.in, d}
	name, ok := fl.names[k]
	if !ok {
		name = join(to.in.prefixes[to.module], d.Name)
		if fl.used[name] {
			// Quint would mix up the two.
			name = join(to.in.prefixes[to.module], to.module.Name, d.Name)
		}
		for base, i := name, 2; fl.used[name]; i++ {
			name = fmt.Sprintf("%s#%d", base, i)
		}
		fl.used[name] = true
		fl.names[k] = name
	}
	if fl.added[k] {
		return name
	}
	fl.added[k] = true
	fl.assumptions(to)
	var def *ir.Def
	// The scope is that of the place which needs the definition.
	outer := fl.scope
	fl.scope = map[string]int{}
	switch d.Kind {
	case syntax.Var:
		fl.spec.Vars = append(fl.spec.Vars, name)
	case syntax.OpDef:
		def = &ir.Def{Name: name, Qualifier: d.Qualifier, Expr: fl.expr(to, d.Expr)}
	case syntax.Const:
		c, ok := to.in.constants[d]
		if !ok {
			fl.errs = append(fl.errs, mistake(span, "QNT500", "Uninitialized const %s. Use: import %s(%s=<value>).*", d.Name, to.module.Name, d.Name))
			break
		}
		def = &ir.Def{Name: name, Qualifier: "pureval", Expr: fl.expr(c.at, c.expr)}
	}
	fl.scope = outer
	if def != nil {
		fl.spec.Defs = append(fl.spec.Defs, def)
	}
	return name
}

// assumptions adds what a module assumes, such as of its constants.
func (fl *flattener) assumptions(at place) {
	if fl.assumed[at] || fl.rest {
		return
	}
	fl.assumed[at] = true
	outer := fl.scope
	fl.scope = map[string]int{}
	for i, d := range at.module.Decls {
		if d.Kind != syntax.Assume {
			continue
		}
		// This name cannot be in a source file.
		name := fmt.Sprintf("%s#%d", join(at.in.prefixes[at.module], at.module.Name, d.Name), i)
		fl.spec.Defs = append(fl.spec.Defs, &ir.Def{Name: name, Qualifier: "val", Expr: fl.expr(at, d.Expr)})
		what := fmt.Sprintf("%s at %v", d.Name, d.Pos)
		if at.in.name != "" {
			what += " for " + at.in.name
		}
		fl.spec.Assumptions = append(fl.spec.Assumptions, ir.Assumption{Def: name, What: what})
	}
	fl.scope = outer
}

// isOperator reports whether a type is that of an operator.
func (p *Program) isOperator(t *syntax.Type) bool {
	for t.Kind == syntax.TypeName && p.Types[t] != nil && p.Types[t].Decl.Type != nil {
		t = p.Types[t].Decl.Type
	}
	return t.Kind == syntax.OperType
}

// local gives a name to something that is defined in an expression, and returns a function
// that ends its scope. No name in the program means two things at one place.
func (fl *flattener) local(what any, name string) (string, func()) {
	if name == "_" {
		return name, func() {}
	}
	if fl.tops[name] || fl.scope[name] > 0 || strings.Contains(name, "::") {
		fl.count++
		name = fmt.Sprintf("%s#%d", name, fl.count)
	}
	fl.scope[name]++
	old, had := fl.locals[what]
	fl.locals[what] = name
	return name, func() {
		fl.scope[name]--
		if had {
			fl.locals[what] = old
		}
	}
}

func (fl *flattener) name(at place, e *syntax.Expr) string {
	ref := fl.p.Refs[e]
	switch {
	case ref == nil:
		return e.Name
	case ref.Param != nil:
		return fl.locals[ref.Param]
	case ref.Local():
		return fl.locals[ref.Decl]
	}
	return fl.global(at, ref, e.Span)
}

func (fl *flattener) expr(at place, e *syntax.Expr) *ir.Expr {
	out := &ir.Expr{Kind: string(e.Kind), Pos: e.Pos}
	switch e.Kind {
	case syntax.Bool:
		out.Value = json.RawMessage(fmt.Sprint(e.Bool))
	case syntax.Int:
		out.Value = json.RawMessage(e.Int.String())
	case syntax.Str:
		out.Value, _ = json.Marshal(e.Name)
	case syntax.Name:
		out.Name = fl.name(at, e)
	case syntax.App:
		out.Opcode = fl.name(at, e)
		for _, a := range e.Args {
			out.Args = append(out.Args, fl.expr(at, a))
		}
	case syntax.Lambda:
		for i := range e.Params {
			name, end := fl.local(&e.Params[i], e.Params[i].Name)
			defer end()
			out.Params = append(out.Params, ir.Param{Name: name})
		}
		out.Expr = fl.expr(at, e.Body)
	case syntax.Let:
		name, end := fl.local(e.Def, e.Def.Name)
		defer end()
		out.Opdef = &ir.Def{Name: name, Qualifier: e.Def.Qualifier, Expr: fl.expr(at, e.Def.Expr)}
		out.Expr = fl.expr(at, e.Body)
	}
	return out
}
