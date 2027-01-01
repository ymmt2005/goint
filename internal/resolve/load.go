// Package resolve finds the files and modules of a spec, and what each name in them stands
// for.
//
// A module that is imported as it is exists once, however many modules import it, and so do
// its variables. An instance, as in import M(N = 3) as m, is a copy of the module, and of
// the modules that this one imports. A name therefore stands for a definition together with
// the instances that lead to it. Follow finds the copy that a name in another copy means.
package resolve

import (
	"cmp"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// Condition is an expression that does not stand in a file.
type Condition struct {
	Expr *syntax.Expr
	// Action is true for the initial action and the step.
	Action bool
	// Temporal is true for a temporal property.
	Temporal bool
}

// Program has all modules of a spec.
type Program struct {
	// Modules has each module after those that it imports.
	Modules []*Module
	// Refs says what the names in expressions stand for, those of operators included. It has
	// no entry for a built-in name.
	Refs map[*syntax.Expr]*Ref
	// Types says it for the names of types.
	Types map[*syntax.Type]*Ref

	// Conditions are what a check needs. See With.
	Conditions []Condition

	// path is the main file.
	path string
	// main is the module to check. It is nil before With.
	main   *Module
	byName map[string]*Module
	// uses has what each definition of a module refers to outside itself.
	uses map[*syntax.Decl][]*Ref
	// stateful remembers the answers of dependsOnCopy.
	stateful map[*syntax.Decl]bool
	// constants has what an instance sets.
	constants map[*syntax.Decl][]*Ref
}

// Module is a module with the names that it can use.
type Module struct {
	*syntax.Module
	names map[string]entries
}

// Property is an invariant or an observation, as a module sees it.
type Property struct {
	Name string
	// Module has the definition, with the name Decl.
	Module, Decl string
	// Copy stands for the definition in this copy of its module. It is the same for all modules that see the same copy.
	Copy string
	// Pos is that of the definition.
	Pos syntax.Pos
	// Temporal is true for a definition with the qualifier temporal.
	Temporal bool
}

func (r *Ref) property(name string) Property {
	c := join(r.module.Name, r.Decl.Name)
	for _, h := range r.hops {
		c += fmt.Sprintf(" in %v", h.inst.Pos)
	}
	return Property{Name: name, Module: r.module.Name, Decl: r.Decl.Name, Copy: c, Pos: r.Decl.Pos, Temporal: r.Decl.Qualifier == "temporal"}
}

// Properties returns the names of the invariants, or of the observations, that the module declares or
// imports, in the order of the source. As in Quint, a name with a prefix is not among them: a module that
// imports several instances may start only one of them. The others are those with a prefix, and those in a module that this
// one needs but that no name here stands for.
func (p *Program) Properties(m *Module, qualifier string) (names, others []Property) {
	type property struct {
		name string
		e    *entry
	}
	var ps []property
	for name, es := range m.names {
		if e, _ := es.choose(); e.Decl.Kind == syntax.OpDef && e.Decl.Qualifier == qualifier {
			ps = append(ps, property{name, e})
		}
	}
	slices.SortFunc(ps, func(a, b property) int {
		return cmp.Or(
			cmp.Compare(a.e.from.Pos.Offset, b.e.from.Pos.Offset),
			cmp.Compare(a.e.Decl.Pos.Offset, b.e.Decl.Pos.Offset),
			cmp.Compare(a.name, b.name))
	})
	// covers reports whether a check of one of some properties is also one of r.
	covers := func(some []*Ref, r *Ref) bool {
		return slices.ContainsFunc(some, func(o *Ref) bool {
			return o.Decl == r.Decl && (o.sameCopy(r) || !p.dependsOnCopy(r.Decl))
		})
	}
	var known, prefixed []*Ref
	for _, q := range ps {
		if !strings.Contains(q.name, "::") {
			names = append(names, q.e.property(q.name))
			known = append(known, &q.e.Ref)
		}
	}
	for _, q := range ps {
		if !covers(known, &q.e.Ref) {
			others = append(others, q.e.property(q.name))
			prefixed = append(prefixed, &q.e.Ref)
		}
	}
	for _, c := range p.copies(m) {
		for _, d := range c.module.Decls {
			r := &Ref{Decl: d, module: c.module, hops: c.hops}
			if d.Kind == syntax.OpDef && d.Qualifier == qualifier && !covers(known, r) && !covers(prefixed, r) {
				others = append(others, r.property(c.name(m, d)))
			}
		}
	}
	return names, others
}

// Property returns the operator that a name of the module stands for, if there is one.
func (m *Module) Property(name string) (Property, bool) {
	e, _ := m.names[name].choose()
	if e == nil || e.Decl.Kind != syntax.OpDef {
		return Property{}, false
	}
	return e.property(name), true
}

// Operators returns the definitions that the module declares or imports, by the names that it has for them, in the order of the source.
func (m *Module) Operators() []Operator {
	var out []Operator
	for name, es := range m.names {
		if e, _ := es.choose(); e.Decl.Kind == syntax.OpDef {
			out = append(out, Operator{name, e.Decl, e.from.Pos.Offset})
		}
	}
	slices.SortFunc(out, func(a, b Operator) int {
		return cmp.Or(cmp.Compare(a.from, b.from), cmp.Compare(a.Decl.Pos.Offset, b.Decl.Pos.Offset), cmp.Compare(a.Name, b.Name))
	})
	return out
}

// Operator is a definition, as a module sees it.
type Operator struct {
	Name string
	Decl *syntax.Decl
	// from is the place of the declaration in the module that brings it.
	from int
}

// moduleCopy is a module, and the instances that lead to it.
type moduleCopy struct {
	module *Module
	hops   []hop
}

// name returns a name for a definition of the copy that tells a reader of the module from where it is. A spec may not be able
// to use it.
func (c moduleCopy) name(from *Module, d *syntax.Decl) string {
	var parts []string
	at := from.Name
	enter := func(module string) {
		if module != at {
			parts = append(parts, module)
		}
	}
	for _, h := range c.hops {
		enter(h.owner.Name)
		parts = append(parts, cmp.Or(prefixOf(h.inst), h.inst.Module))
		at = h.inst.Module
	}
	enter(c.module.Name)
	return join(append(parts, d.Name)...)
}

// copies returns what a module imports, directly or not, once for each way through different instances.
func (p *Program) copies(m *Module) []moduleCopy {
	var out []moduleCopy
	var walk func(c moduleCopy)
	bring := func(c moduleCopy, d *syntax.Decl) {
		next := moduleCopy{module: p.byName[d.Module], hops: c.hops}
		if d.Kind == syntax.Instance {
			next.hops = append(slices.Clone(c.hops), hop{owner: c.module, inst: d})
		}
		if slices.ContainsFunc(out, func(o moduleCopy) bool {
			return o.module == next.module && (&Ref{hops: o.hops}).sameCopy(&Ref{hops: next.hops})
		}) {
			return
		}
		out = append(out, next)
		walk(next)
	}
	walk = func(c moduleCopy) {
		imported := map[string]bool{}
		for _, d := range c.module.Decls {
			if d.Kind == syntax.Import || d.Kind == syntax.Instance {
				imported[d.Module], imported[d.As] = true, true
				bring(c, d)
			}
		}
		for _, d := range c.module.Decls {
			// An export of what is not imported is an import, too.
			if d.Kind == syntax.Export && !imported[d.Module] {
				bring(c, d)
			}
		}
	}
	walk(moduleCopy{module: m})
	return out
}

// Uses returns the modules that a module needs: itself, and what it imports, directly or not.
func (p *Program) Uses(m *Module) []*Module {
	out := []*Module{m}
	for _, c := range p.copies(m) {
		if !slices.Contains(out, c.module) {
			out = append(out, c.module)
		}
	}
	return out
}

// Load reads a file and all files that it imports. If the error is of the type syntax.Errors,
// the spec has mistakes.
func Load(path string) (*Program, error) { return LoadWith(path, os.ReadFile) }

// LoadWith is Load with another way to read files.
func LoadWith(path string, read func(path string) ([]byte, error)) (*Program, error) {
	path = filepath.Clean(path)
	files, errs, err := loadFiles(path, read)
	if err != nil {
		return nil, err
	}
	if len(errs) > 0 {
		return nil, errs
	}
	p := &Program{
		path:      path,
		Refs:      map[*syntax.Expr]*Ref{},
		Types:     map[*syntax.Type]*Ref{},
		byName:    map[string]*Module{},
		uses:      map[*syntax.Decl][]*Ref{},
		stateful:  map[*syntax.Decl]bool{},
		constants: map[*syntax.Decl][]*Ref{},
	}
	var modules []*Module
	for _, f := range files {
		for _, sm := range f.Modules {
			m := &Module{Module: sm, names: map[string]entries{}}
			if p.byName[m.Name] != nil {
				errs = append(errs, mistake(m.Span, "QNT101", "Multiple modules conflict on the same name: %s", m.Name))
				continue
			}
			p.byName[m.Name] = m
			modules = append(modules, m)
		}
	}
	if len(errs) > 0 {
		return nil, errs
	}
	if errs := p.sort(modules); len(errs) > 0 {
		return nil, errs
	}
	for _, m := range p.Modules {
		r := &resolver{p: p, m: m}
		r.module()
		errs = append(errs, r.errs...)
	}
	if len(errs) > 0 {
		return nil, errs
	}
	return p, nil
}

// Main returns the module to check. Without a name, it is the only one in the main file, or
// the one with the name of that file.
func (p *Program) Main(name string) (*Module, error) {
	if name == "" {
		name = strings.TrimSuffix(filepath.Base(p.path), ".qnt")
		var own []*Module
		for _, m := range p.Modules {
			if m.Pos.File.Path == p.path {
				own = append(own, m)
			}
		}
		if len(own) == 1 {
			return own[0], nil
		}
	}
	if m := p.byName[name]; m != nil {
		return m, nil
	}
	return nil, fmt.Errorf("%s has no module %s", p.path, name)
}

// Constant returns the constant that an instance sets with one of its overrides.
func (p *Program) Constant(instance *syntax.Decl, override int) *syntax.Decl {
	if ref := p.constants[instance][override]; ref != nil {
		return ref.Decl
	}
	return nil
}

// Override returns the value of a constant for the module that the instances lead to, from the outside to the inside, and the instances that lead to where the names
// in it have their meaning. The value is nil if no instance sets the constant. Only package reference uses it. Package lower has Place.Constant, so that a mistake in one of them
// shows.
func (p *Program) Override(instances []*syntax.Decl, constant *syntax.Decl) (*syntax.Expr, []*syntax.Decl) {
	for i := len(instances) - 1; i >= 0; i-- {
		for j, ref := range p.constants[instances[i]] {
			// An instance can also set the constants of an instance in its module.
			if ref != nil && ref.Decl == constant && slices.Equal(ref.Instances(), instances[i+1:]) {
				return instances[i].Overrides[j].Expr, instances[:i]
			}
		}
	}
	return nil, nil
}

// SortErrors puts mistakes in the order of the source, with those in conditions at the end. It drops equal ones, since a
// mistake can show up wherever a definition is used.
func (p *Program) SortErrors(errs syntax.Errors) syntax.Errors {
	order := map[*syntax.File]int{}
	for i, m := range p.Modules {
		if _, ok := order[m.Pos.File]; !ok {
			order[m.Pos.File] = i
		}
	}
	for i, c := range p.Conditions {
		order[c.Expr.Pos.File] = len(p.Modules) + i
	}
	slices.SortStableFunc(errs, func(a, b *syntax.Error) int {
		return cmp.Or(cmp.Compare(order[a.Pos.File], order[b.Pos.File]), cmp.Compare(a.Pos.Offset, b.Pos.Offset))
	})
	return slices.CompactFunc(errs, func(a, b *syntax.Error) bool { return *a == *b })
}

func mistake(at syntax.Span, code, format string, args ...any) *syntax.Error {
	return &syntax.Error{Span: at, Code: code, Msg: fmt.Sprintf(format, args...)}
}

// loadFiles returns the main file and those that it leads to.
func loadFiles(path string, read func(path string) ([]byte, error)) ([]*syntax.File, syntax.Errors, error) {
	parse := func(path string) (*syntax.File, error) {
		b, err := read(path)
		if err != nil {
			return nil, err
		}
		return syntax.Parse(path, string(b))
	}
	main, err := parse(path)
	if errs, ok := err.(syntax.Errors); ok {
		return nil, errs, nil
	}
	if err != nil {
		return nil, nil, err
	}
	// Two relative paths can lead to one file.
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, nil, err
	}
	files := []*syntax.File{main}
	var errs syntax.Errors
	// Some file systems do not tell names with other cases apart. There, one file could be
	// loaded twice.
	seen := map[string]string{strings.ToLower(abs): abs}
	for i := 0; i < len(files); i++ {
		for _, m := range files[i].Modules {
			for _, d := range m.Decls {
				if d.From == "" {
					continue
				}
				from := filepath.Join(filepath.Dir(files[i].Path), d.From+".qnt")
				abs, err := filepath.Abs(from)
				if err != nil {
					return nil, nil, err
				}
				if old := seen[strings.ToLower(abs)]; old == abs {
					continue
				} else if old != "" {
					errs = append(errs, mistake(d.Span, "QNT408", "Importing two files that only differ in case: %s vs. %s. Choose one way.", old, abs))
					continue
				}
				seen[strings.ToLower(abs)] = abs
				f, err := parse(from)
				if es, ok := err.(syntax.Errors); ok {
					errs = append(errs, es...)
					continue
				}
				if err != nil {
					if pe := (*os.PathError)(nil); errors.As(err, &pe) {
						err = pe.Err
					}
					errs = append(errs, mistake(d.Span, "QNT013", "import ... from '%s': could not load %s: %v", d.From, from, err))
					continue
				}
				files = append(files, f)
			}
		}
	}
	return files, errs, nil
}

// sort puts each module after those that it imports.
func (p *Program) sort(modules []*Module) syntax.Errors {
	var errs syntax.Errors
	const (
		active = 1
		done   = 2
	)
	state := map[*Module]int{}
	var trail []*Module
	var visit func(m *Module)
	visit = func(m *Module) {
		state[m] = active
		trail = append(trail, m)
		for _, d := range m.Decls {
			if d.Kind != syntax.Import && d.Kind != syntax.Instance && d.Kind != syntax.Export {
				continue
			}
			to := p.byName[d.Module]
			switch {
			case d.Kind == syntax.Export && (to == nil || slices.ContainsFunc(m.Decls, func(i *syntax.Decl) bool {
				return i.Kind != syntax.Export && (i.As == d.Module || i.Module == d.Module)
			})):
				// It is the prefix or the module of an import, which counts already.
			case to == nil:
				errs = append(errs, mistake(d.Span, "QNT405", "Module '%s' not found", d.Module))
			case to == m:
				verb := map[syntax.DeclKind]string{syntax.Import: "import", syntax.Instance: "instantiate", syntax.Export: "export"}[d.Kind]
				errs = append(errs, mistake(d.Span, "QNT407", "Cannot %s '%s' inside '%s'", verb, m.Name, m.Name))
			case state[to] == active:
				var names []string
				for _, c := range trail[slices.Index(trail, to):] {
					names = append(names, c.Name)
				}
				errs = append(errs, mistake(d.Span, "QNT098", "Cyclic imports among: %s", strings.Join(names, ", ")))
			case state[to] == 0:
				visit(to)
			}
		}
		trail = trail[:len(trail)-1]
		state[m] = done
		p.Modules = append(p.Modules, m)
	}
	for _, m := range modules {
		if state[m] == 0 {
			visit(m)
		}
	}
	return errs
}
