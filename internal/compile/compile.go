// Package compile makes a program for package check of a module.
package compile

import (
	"github.com/ymmt2005/goint/internal/effects"
	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/types"
)

// Module checks the types and effects of a module, and makes a program of it. The actions are the initial one and the
// step. They and the properties are expressions, with the names that the module can use. The result has the name of a
// definition in the program for each of them, with the actions first. If the error is of the type syntax.Errors, the spec
// has mistakes.
func Module(p *resolve.Program, main *resolve.Module, actions, properties []string) (*ir.Spec, []string, error) {
	p, err := p.With(main, actions, properties)
	if err != nil {
		return nil, nil, err
	}
	info, err := types.Check(p)
	if err != nil {
		return nil, nil, err
	}
	if err := effects.Check(p, info); err != nil {
		return nil, nil, err
	}
	return p.Flatten()
}
