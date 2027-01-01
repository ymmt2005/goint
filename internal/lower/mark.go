package lower

import (
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
)

// refuses translates a condition with a reason to refuse a call. Without a text, the condition is the reason. If a mutant put something else there, which is no condition, the reason went with the condition.
func (b *builder) refuses(e *syntax.Expr, in scope) result {
	r := b.expr(e.Body, in)
	if !canBeValue(r) {
		if syntax.IsLoose(e.Def.Name) {
			return r
		}
		b.fail(e.Body.Span, "goint", "//goint:refuses must stand above a condition, but this does something")
	}
	reason := e.Def.Expr.Name
	if reason == "" {
		reason = textOf(e.Body.Span)
	}
	if b.program && !slices.Contains(b.refusals, e.Body.Pos) {
		b.refusals = append(b.refusals, e.Body.Pos)
	}
	return result{value: r.value, action: &core.Guard{Cond: r.value, Refuses: reason, Pos: e.Body.Pos}, effect: r.effect, live: r.live}
}

// textOf returns the text of a condition on one line, without its comments and what goint made of them.
func textOf(at syntax.Span) string {
	src := at.Pos.File.Src[at.Pos.Offset:at.End]
	tokens, _, err := syntax.Tokens(src)
	if err != nil {
		panic("goint: an expression has other tokens alone than in its file: " + err.Error())
	}
	var b strings.Builder
	last := 0
	for i := 0; i < len(tokens); i++ {
		if t := tokens[i]; t.Text == "val" && i+1 < len(tokens) && syntax.MarkOf(tokens[i+1].Text) != "" {
			for tokens[i].Text != ";" {
				i++
			}
			continue
		}
		if b.Len() > 0 && tokens[i].Pos > last {
			b.WriteString(" ")
		}
		b.WriteString(tokens[i].Text)
		last = tokens[i].End
	}
	return b.String()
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
		if syntax.IsLoose(e.Def.Name) {
			return r
		}
		b.fail(e.Def.Expr.Span, "goint", "//goint:answer must stand above what an action does, but this only has conditions")
	}
	if a := r.asAction(e.Body.Pos); a != nil {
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
