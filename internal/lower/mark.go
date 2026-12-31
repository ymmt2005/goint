package lower

import (
	"strings"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
)

// refuses translates a condition with a reason to refuse a call. Without a text, the condition is the reason.
func (b *builder) refuses(e *syntax.Expr, in scope) result {
	r := b.expr(e.Body, in)
	if r.effect.unknown {
		return r
	}
	if !canBeValue(r) {
		b.fail(e.Body.Span, "goint", "//goint:refuses must stand above a condition, but this does something")
	}
	reason := e.Def.Expr.Name
	if reason == "" {
		reason = strings.Join(strings.Fields(e.Body.Pos.File.Src[e.Body.Pos.Offset:e.Body.End]), " ")
	}
	return result{value: r.value, action: &core.Guard{Cond: r.value, Refuses: reason, Pos: e.Body.Pos}, effect: r.effect, live: r.live}
}

// answer translates an action with an answer. The definition has a name only for goint, so a mistake in it is one in the comment.
func (b *builder) answer(e *syntax.Expr, in scope) result {
	is := b.expr(e.Def.Expr, in)
	r := b.expr(e.Body, in)
	if is.effect.unknown || r.effect.unknown {
		return broken
	}
	if !canBeValue(is) {
		b.fail(e.Def.Expr.Span, "goint", "//goint:answer needs a value")
	}
	b.noMode(is.effect, e.Def.Expr.Span, "//goint:answer needs a value", "")
	if len(r.effect.sets[update]) == 0 {
		b.fail(e.Def.Expr.Span, "goint", "//goint:answer must stand above what an action does, but this only has conditions")
	}
	if a := r.asAction(); a != nil {
		r.action = &core.Answer{Is: is.value, In: a, Pos: e.Def.Expr.Pos}
	}
	r.effect.sets[read] = union(r.effect.sets[read], is.effect.sets[read])
	r.live = r.live || is.live
	r.variable, r.param = nil, nil
	return r
}

// canBeValue is isValue, but for a parameter of which nothing is known, only its argument says it.
func canBeValue(r result) bool {
	return r.value != nil && len(r.effect.sets[update].known()) == 0 && len(r.effect.sets[choice].known()) == 0
}
