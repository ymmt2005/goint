package resolve

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// Ref is what a name stands for.
type Ref struct {
	// Decl is the definition, or nil for a parameter.
	Decl  *syntax.Decl
	Param *syntax.Param

	// module is where Decl is. It is nil for a parameter and a definition in an expression.
	module *Module
	// hops are the instances that lead to the definition.
	hops []hop
	// prefix is what the imports put before the name, after the last hop.
	prefix string
}

// hop is a step into an instance.
type hop struct {
	// prefix is what the imports before this step put before the name of the owner.
	prefix string
	// owner is the module that has the instance.
	owner *Module
	inst  *syntax.Decl
}

// Local reports whether the name is only known inside an expression.
func (r *Ref) Local() bool { return r.module == nil }

// Instances returns the instances that lead to the definition, from the outside to the inside. A
// variable of the state exists once for each such way.
func (r *Ref) Instances() []*syntax.Decl {
	var out []*syntax.Decl
	for _, h := range r.hops {
		out = append(out, h.inst)
	}
	return out
}

// sameCopy reports whether both lead through the same instances.
func (r *Ref) sameCopy(o *Ref) bool {
	return slices.EqualFunc(r.hops, o.hops, func(a, b hop) bool { return a.inst == b.inst })
}

// entry is a definition that a name of a module can stand for.
type entry struct {
	Ref
	// hidden is true for what a module only imports. Others cannot import it from there.
	hidden bool
	// leaked is true for a constant that is only here because an instance may have to set
	// it: a module on the way here hides it.
	leaked bool
	// from is the declaration that brought it here.
	from *syntax.Decl
}

// entries are all that a name can stand for. They have the same definition, each in another
// copy of its module.
type entries []*entry

// choose returns what the name stands for, and another meaning that it could have as well, or
// nil.
func (es entries) choose() (e, other *entry) {
	for _, leaked := range []bool{false, true} {
		for _, c := range es {
			switch {
			case c.leaked != leaked:
			case e == nil:
				e = c
			default:
				return e, c
			}
		}
		if e != nil {
			break
		}
	}
	return e, nil
}

// apart returns the places that make two copies of one definition different: the first instances
// that they do not share. For the module as it is, it is the import that brings it here.
func (e *entry) apart(o *entry) (syntax.Pos, syntax.Pos) {
	same := 0
	for same < min(len(e.hops), len(o.hops)) && e.hops[same].inst == o.hops[same].inst {
		same++
	}
	at := func(e *entry) syntax.Pos {
		if same < len(e.hops) {
			return e.hops[same].inst.Pos
		}
		return e.from.Pos
	}
	return at(e), at(o)
}

func join(names ...string) string {
	names = slices.DeleteFunc(slices.Clone(names), func(s string) bool { return s == "" })
	return strings.Join(names, "::")
}

// builtin has the names that Quint reserves for operators and values.
var builtin = func() map[string]bool {
	m := map[string]bool{}
	for n := range strings.FieldsSeq(`
		not and or iff implies exists forall in union contains fold intersect exclude subseteq map applyTo
		filter powerset flatten allLists allListsUpTo getOnlyElement chooseSome apalache::generate oneOf
		isFinite size get put keys mapBy setToMap setOfMaps set setBy fields with tuples append concat head
		tail length nth indices replaceAt slice select foldl foldr to always eventually next then expect reps
		fail assert orKeep mustChange enabled weakFair strongFair leadsTo Bool Int Nat Set Map List Tup Rec
		range igt ilt igte ilte iadd isub iuminus imul idiv imod ipow actionAll actionAny field fieldNames item
		assign of eq neq ite cross difference matchVariant variant q::debug q::lastTrace q::test q::testOnce`) {
		m[n] = true
	}
	return m
}()

// resolver finds the names of a module.
type resolver struct {
	p    *Program
	m    *Module
	errs syntax.Errors

	// scope has the names inside the current expression. The last one of a name counts.
	scope map[string][]local
	depth int
	// inside are the definitions around the current place, with the declaration first.
	inside []*syntax.Decl
	// calls has what each definition needs, to find those that need themselves.
	calls map[*syntax.Decl][]*syntax.Decl
}

type local struct {
	*Ref
	depth int
}

func (r *resolver) fail(at syntax.Span, code, format string, args ...any) {
	r.errs = append(r.errs, mistake(at, code, format, args...))
}

func (r *resolver) module() {
	for _, d := range r.m.Decls {
		switch d.Kind {
		case syntax.Import, syntax.Instance:
			r.bring(d)
		case syntax.Export:
		default:
			if d.Name == "_" {
				break
			}
			if builtin[d.Name] {
				r.fail(d.Span, "QNT101", "Built-in name '%s' is redefined in module '%s'", d.Name, r.m.Name)
				break
			}
			r.add(d.Name, entry{Ref: Ref{Decl: d, module: r.m}, from: d})
		}
	}
	for _, d := range r.m.Decls {
		if d.Kind == syntax.Export {
			r.export(d)
		}
	}
	r.calls = map[*syntax.Decl][]*syntax.Decl{}
	for _, d := range r.m.Decls {
		r.scope = map[string][]local{}
		r.depth = 0
		r.inside = []*syntax.Decl{d}
		r.types(d.Type)
		for i := range d.Overrides {
			r.expr(d.Overrides[i].Expr)
		}
		r.expr(d.Expr)
	}
	r.cycles(r.m.Decls)
}

// expression reads an expression that stands in a module, but not in its source.
func (p *Program) expression(m *Module, text string) (*syntax.Expr, error) {
	e, err := syntax.ParseExpr(fmt.Sprintf("<expression %q>", text), text)
	if err != nil {
		return nil, err
	}
	r := &resolver{p: p, m: m, scope: map[string][]local{}, calls: map[*syntax.Decl][]*syntax.Decl{}}
	r.inside = []*syntax.Decl{{}}
	r.expr(e)
	r.cycles(r.inside)
	if len(r.errs) > 0 {
		return nil, r.errs
	}
	return e, nil
}

// add makes a name known in the module.
func (r *resolver) add(name string, e entry) {
	for _, old := range r.m.names[name] {
		if old.Decl != e.Decl {
			for _, at := range []*syntax.Decl{old.from, e.from} {
				r.fail(at.Span, "QNT101", "Conflicting definitions found for name '%s' in module '%s'", name, r.m.Name)
			}
			return
		}
		if old.sameCopy(&e.Ref) {
			old.hidden = old.hidden && e.hidden
			old.leaked = old.leaked && e.leaked
			return
		}
	}
	r.m.names[name] = append(r.m.names[name], &e)
}

// visible returns the names that others can import from a module. Constants are always among
// them, since an instance has to set them.
func (m *Module) visible() map[string]entries {
	out := map[string]entries{}
	for name, es := range m.names {
		if strings.Contains(name, " ") {
			// The parser has made this name up, and another file can have the same.
			continue
		}
		for _, e := range es {
			if !e.hidden || e.Decl.Kind == syntax.Const {
				out[name] = append(out[name], e)
			}
		}
	}
	return out
}

// through returns an entry as it looks after an import with a prefix, or after an instance.
func (r *resolver) through(d *syntax.Decl, prefix string, e *entry) entry {
	out := *e
	switch {
	case d.Kind == syntax.Instance:
		out.hops = append([]hop{{owner: r.m, inst: d}}, e.hops...)
	case len(e.hops) > 0:
		out.hops = slices.Clone(e.hops)
		out.hops[0].prefix = join(prefix, e.hops[0].prefix)
	default:
		out.prefix = join(prefix, e.prefix)
	}
	out.leaked = e.leaked || e.hidden
	return out
}

// bring adds the names of an import or an instance.
func (r *resolver) bring(d *syntax.Decl) {
	from := r.p.byName[d.Module]
	for i, o := range d.Overrides {
		e, other := from.names[o.Name].choose()
		var ref *Ref
		switch {
		case e == nil:
			r.fail(o.Span, "QNT406", "Instantiation error: '%s' not found in '%s'", o.Name, d.Module)
		case e.Decl.Kind != syntax.Const:
			r.fail(o.Span, "QNT406", "Instantiation error: '%s' is not a constant in '%s'", o.Name, d.Module)
		case slices.ContainsFunc(d.Overrides[:i], func(before syntax.Override) bool { return before.Name == o.Name }):
			r.fail(o.Span, "QNT406", "Instantiation error: '%s' gets two values", o.Name)
		case other != nil:
			at, or := e.apart(other)
			r.fail(o.Span, "QNT406", "Instantiation error: '%s' of '%s' can come from %v or from %v, and these are different copies of module '%s'",
				o.Name, d.Module, at, or, e.module.Name)
		case r.p.isSet(&e.Ref):
			r.fail(o.Span, "QNT406", "Instantiation error: '%s' already has a value in '%s'", o.Name, d.Module)
		default:
			ref = &e.Ref
		}
		r.p.constants[d] = append(r.p.constants[d], ref)
	}
	r.names(d, d, true)
}

// isSet reports whether an instance that leads to a constant gives it a value.
func (p *Program) isSet(c *Ref) bool {
	for i, h := range c.hops {
		rest := &Ref{hops: c.hops[i+1:]}
		if slices.ContainsFunc(p.constants[h.inst], func(set *Ref) bool { return set != nil && set.Decl == c.Decl && set.sameCopy(rest) }) {
			return true
		}
	}
	return false
}

// prefixOf returns what an import or an export puts before the names.
func prefixOf(d *syntax.Decl) string {
	switch {
	case d.As != "":
		return d.As
	case d.Member != "":
		return ""
	}
	return d.Module
}

// names adds the names that d takes from another module, in the way of via. The two differ
// only for an export.
func (r *resolver) names(d, via *syntax.Decl, hidden bool) {
	prefix := prefixOf(d)
	seen := r.p.byName[via.Module].visible()
	if d.Member != "" && d.Member != "*" {
		es := seen[d.Member]
		if es == nil {
			r.fail(d.Span, "QNT404", "Name '%s::%s' not found", d.Module, d.Member)
			return
		}
		seen = map[string]entries{d.Member: es}
	}
	for _, name := range slices.Sorted(maps.Keys(seen)) {
		for _, old := range seen[name] {
			e := r.through(via, prefix, old)
			e.hidden = hidden
			e.from = d
			r.add(join(prefix, name), e)
		}
	}
}

// export makes names known to those that import this module. What it names is a prefix of an
// import or an instance, or else a module. If this module has only instances of that one, they are
// exported, and otherwise the module as it is.
func (r *resolver) export(d *syntax.Decl) {
	var prefixed, instances []*syntax.Decl
	plain, sameName := false, false
	for _, i := range r.m.Decls {
		if i.Kind != syntax.Import && i.Kind != syntax.Instance {
			continue
		}
		if i.As == d.Module {
			prefixed = append(prefixed, i)
			sameName = sameName || i.Kind == syntax.Instance && i.Module == d.Module
		}
		if i.Module == d.Module {
			if i.Kind == syntax.Instance {
				instances = append(instances, i)
			} else {
				plain = true
			}
		}
	}
	switch {
	case len(prefixed) > 0:
		for _, i := range prefixed {
			r.names(d, i, false)
		}
		if sameName && plain {
			// The name can be that of the instance or of the module. So whoever uses what this
			// exports gets an error.
			r.names(d, d, false)
		}
	case !plain && len(instances) > 0:
		for _, i := range instances {
			r.names(d, i, false)
		}
	case r.p.byName[d.Module] == nil:
		r.fail(d.Span, "QNT405", "Module '%s' not found", d.Module)
	default:
		r.names(d, d, false)
	}
}

// lookup returns what a name stands for, or nil.
func (r *resolver) lookup(name string, at syntax.Span) *Ref {
	if ls := r.scope[name]; len(ls) > 0 {
		return ls[len(ls)-1].Ref
	}
	e, other := r.m.names[name].choose()
	if e == nil {
		return nil
	}
	if other != nil && r.p.dependsOnCopy(e.Decl) {
		first, second := e.apart(other)
		r.fail(at, "QNT101", "'%s' can come from %v or from %v, and these are different copies of module '%s'", name,
			first, second, e.module.Name)
	}
	return &e.Ref
}

// dependsOnCopy reports whether a definition can differ between two copies of its module.
// It cannot if it leads to no variable and no constant.
func (p *Program) dependsOnCopy(d *syntax.Decl) bool {
	if out, ok := p.stateful[d]; ok {
		return out
	}
	// A definition that needs itself is a mistake. This ends the search.
	p.stateful[d] = false
	out := d.Kind == syntax.Var || d.Kind == syntax.Const
	for _, u := range p.uses[d] {
		out = out || p.dependsOnCopy(u.Decl)
	}
	p.stateful[d] = out
	return out
}

// use notes that the definitions around this place need something.
func (r *resolver) use(ref *Ref) {
	if ref.Decl == nil {
		return
	}
	if !ref.Local() {
		r.p.uses[r.inside[0]] = append(r.p.uses[r.inside[0]], ref)
	}
	for _, d := range r.inside {
		r.calls[d] = append(r.calls[d], ref.Decl)
		if len(ref.hops) > 0 {
			r.calls[d] = append(r.calls[d], ref.hops[0].inst)
		}
	}
}

// push makes a name known in an expression, and returns a function that ends that.
func (r *resolver) push(name string, at syntax.Span, ref *Ref) func() {
	if name == "_" {
		return func() {}
	}
	if builtin[name] {
		r.fail(at, "QNT101", "Built-in name '%s' is redefined in module '%s'", name, r.m.Name)
	}
	for _, l := range r.scope[name] {
		if l.depth == r.depth {
			r.fail(at, "QNT101", "Conflicting definitions found for name '%s' in module '%s'", name, r.m.Name)
		}
	}
	r.scope[name] = append(r.scope[name], local{ref, r.depth})
	return func() { r.scope[name] = r.scope[name][:len(r.scope[name])-1] }
}

func (r *resolver) expr(e *syntax.Expr) {
	if e == nil {
		return
	}
	switch e.Kind {
	case syntax.Name, syntax.App:
		if !builtin[e.Name] {
			ref := r.lookup(e.Name, e.Span)
			if ref == nil || ref.Decl != nil && ref.Decl.Kind == syntax.TypeDef {
				r.fail(e.Span, "QNT404", "Name '%s' not found", e.Name)
			} else {
				r.p.Refs[e] = ref
				r.use(ref)
			}
		}
		for _, a := range e.Args {
			r.expr(a)
		}
	case syntax.Lambda:
		r.depth++
		var pops []func()
		for i := range e.Params {
			p := &e.Params[i]
			pops = append(pops, r.push(p.Name, p.Span, &Ref{Param: p}))
		}
		for _, p := range e.Params {
			r.types(p.Type)
		}
		r.expr(e.Body)
		for _, pop := range pops {
			pop()
		}
		r.depth--
	case syntax.Let:
		// Quint counts the definition as deeper than its scope. So a parameter in the scope
		// must not have its name, though one that is deeper can.
		r.depth += 2
		r.inside = append(r.inside, e.Def)
		// Its own name does not hide a type there.
		r.types(e.Def.Type)
		pop := r.push(e.Def.Name, e.Def.Span, &Ref{Decl: e.Def})
		r.expr(e.Def.Expr)
		r.inside = r.inside[:len(r.inside)-1]
		r.depth--
		r.expr(e.Body)
		pop()
		r.depth--
	}
}

func (r *resolver) types(t *syntax.Type) {
	if t == nil {
		return
	}
	if t.Kind == syntax.TypeName || t.Kind == syntax.AppType {
		e, _ := r.m.names[t.Name].choose()
		if e == nil || e.Decl.Kind != syntax.TypeDef || len(r.scope[t.Name]) > 0 {
			// As in Quint, types share their names with everything else, so a parameter hides a type.
			r.fail(t.Span, "QNT404", "Type alias '%s' not found", t.Name)
		} else {
			r.p.Types[t] = &e.Ref
			r.use(&e.Ref)
		}
	}
	for _, a := range t.Args {
		r.types(a)
	}
	for _, f := range t.Fields {
		r.types(f.Type)
	}
}

// cycles refuses definitions that need themselves.
func (r *resolver) cycles(decls []*syntax.Decl) {
	// index and low are those of Tarjan's algorithm for strongly connected components.
	index, low := map[*syntax.Decl]int{}, map[*syntax.Decl]int{}
	onStack := map[*syntax.Decl]bool{}
	var stack []*syntax.Decl
	var visit func(d *syntax.Decl)
	visit = func(d *syntax.Decl) {
		index[d] = len(index) + 1
		low[d] = index[d]
		stack = append(stack, d)
		onStack[d] = true
		for _, c := range r.calls[d] {
			if index[c] == 0 {
				visit(c)
				low[d] = min(low[d], low[c])
			} else if onStack[c] {
				low[d] = min(low[d], index[c])
			}
		}
		if low[d] != index[d] {
			return
		}
		at := slices.Index(stack, d)
		group := slices.Clone(stack[at:])
		stack = stack[:at]
		for _, g := range group {
			onStack[g] = false
			if len(group) > 1 || slices.Contains(r.calls[g], g) {
				r.fail(g.Span, "QNT099", "Found cyclic declarations. Use fold and foldl instead of recursion")
			}
		}
	}
	for _, d := range decls {
		if index[d] == 0 {
			visit(d)
		}
	}
}
