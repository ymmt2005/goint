package resolve

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// With returns a program for the check of a module. The conditions are the actions, which are the initial one and the
// step, and then the properties and the temporal properties. They are in the language of Quint, with the names that the module can use. With does not
// change p.
func (p *Program) With(main *Module, actions, properties, temporal []string) (*Program, error) {
	own, err := p.with(main, slices.Concat(actions, properties, temporal), len(actions))
	if err != nil {
		return nil, err
	}
	for i, c := range own.Conditions {
		own.Conditions[i].Temporal = i >= len(actions)+len(properties)
		// A value such as 1 > 2 allows no step, and then every invariant holds. Like Quint, goint only refuses the
		// name of one, and no longer expression.
		if ref := own.Refs[c.Expr]; c.Action && c.Expr.Kind == syntax.Name && ref != nil && Kind(ref.Decl) != "action" {
			return nil, syntax.Errors{{Span: c.Expr.Span, Code: "QNT501",
				Msg: fmt.Sprintf("%s %s is no action, so it cannot be the initial action or the step", Kind(ref.Decl), c.Expr.Name)}}
		}
	}
	return own, nil
}

// WithTests is With for tests. They are names of definitions, and can do what an action can do.
func (p *Program) WithTests(main *Module, tests []string) (*Program, error) {
	return p.with(main, tests, len(tests))
}

func (p *Program) with(main *Module, texts []string, actions int) (*Program, error) {
	own := *p
	own.Refs, own.Types = maps.Clone(p.Refs), maps.Clone(p.Types)
	own.uses, own.stateful = maps.Clone(p.uses), maps.Clone(p.stateful)
	own.main, own.Conditions = main, nil
	for i, text := range texts {
		e, err := own.expression(main, text)
		if err != nil {
			return nil, err
		}
		own.Conditions = append(own.Conditions, Condition{Expr: e, Action: i < actions})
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
