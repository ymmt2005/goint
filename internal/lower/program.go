package lower

import (
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// checkAll checks all modules by themselves.
func (b *builder) checkAll() error {
	for _, m := range b.p.Modules {
		for _, d := range m.Decls {
			b.summary(d)
		}
	}
	return b.result()
}

func (b *builder) result() error {
	if len(b.errs) > 0 {
		return b.p.SortErrors(b.errs)
	}
	return nil
}

// Program checks a program that With or WithTests of package resolve returned, and translates it. If the error is of the type syntax.Errors, the spec has mistakes.
func Program(p *resolve.Program, info *types.Info) (*core.Program, error) {
	b := newBuilder(p, info)
	checked := b.checkAll()
	b.reset()
	b.wrong = checked != nil
	b.program = true
	main := p.MainPlace()
	out := &core.Program{}
	for i, c := range p.Conditions {
		b.guard(func() { out.Conditions = append(out.Conditions, b.conditionOf(i, c, main)) })
	}
	if checked != nil || len(b.errs) > 0 {
		return nil, b.result()
	}
	b.guard(func() { b.reach(main) })
	if len(b.lacks) > 0 {
		// The first use of each constant is enough.
		var out syntax.Errors
		for _, e := range b.p.SortErrors(b.lacks) {
			if !slices.ContainsFunc(out, func(o *syntax.Error) bool { return o.Msg == e.Msg }) {
				out = append(out, e)
			}
		}
		return nil, out
	}
	// The other definitions of the module can bring variables with them.
	for _, d := range main.Module().Decls {
		switch d.Kind {
		case syntax.Var:
			b.variable(main, d)
		case syntax.OpDef:
			b.summary(d).effect.change(func(a atom) set { return b.moved(a, main) })
		}
	}
	out.Vars, out.Assumptions, out.Names, out.Refusals = b.order, b.assumptions, b.named, b.refusals
	return out, b.result()
}

// conditionOf translates an initial action, a step, a test or a property.
func (b *builder) conditionOf(i int, c resolve.Condition, main resolve.Place) *core.Func {
	if c.Temporal {
		return b.property(i, c, main)
	}
	if !c.Action && !b.wrong && b.isFormal(c.Expr, scope{at: main}) {
		b.fail(c.Expr.Span, "QNT200", "this is a temporal property, and no condition on a state")
	}
	evaluate := b.condition
	if c.Action {
		evaluate = b.expr
	}
	r := evaluate(c.Expr, scope{at: main})
	if c.Action {
		b.noMode(r.effect, c.Expr.Span, "this must be an action", "")
	}
	if s := r.effect.sets[update]; !c.Action && len(s) > 0 {
		b.fail(c.Expr.Span, "QNT200", "a property can only read the state, but this updates %v", s)
	}
	f := &core.Func{Name: fmt.Sprintf("condition %d", i), Pos: c.Expr.Pos, Value: r.value}
	if c.Action {
		f.Action = r.asAction(c.Expr.Pos)
	}
	// After another mistake, this may only follow from it.
	if noValue := f.Value == nil && (f.Action == nil || !c.Action); noValue && !b.wrong {
		b.fail(c.Expr.Span, "QNT200", "this has no value in a state")
	}
	return f
}

// reach adds what a module assumes, such as of its constants. It leaves out what it assumes of a constant that has no value yet: a test of the module is possible
// if it does not need the constant. An instance with a value has the assumption.
func (b *builder) reach(at resolve.Place) {
	if !b.program || b.assumed[at] {
		return
	}
	b.assumed[at] = true
	for _, d := range at.Module().Decls {
		if d.Kind != syntax.Assume {
			continue
		}
		what := fmt.Sprintf("%s at %v", d.Name, d.Pos)
		if name := at.Instance(); name != "" {
			what += " for " + name
		}
		outer, lacks := b.context, b.lacks
		b.context, b.lacks = newContext(), nil
		r := b.expr(d.Expr, scope{at: at})
		if r.value == nil {
			b.fail(d.Expr.Span, "QNT200", "an assumption must have a value")
		}
		if len(b.lacks) == 0 {
			b.assumptions = append(b.assumptions, &core.Func{Name: what, Pos: d.Pos, Value: r.value})
		}
		b.context, b.lacks = outer, lacks
	}
}
