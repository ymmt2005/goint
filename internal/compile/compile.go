// Package compile makes programs of a spec. It checks the names, the types and the effects.
package compile

import (
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/lower"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// Module makes a program for packages check and sim. The actions are the initial one and the step. They and the properties are expressions, with the names that the module can use.
// The conditions of the program are the actions, and then the properties. If the error is of the type syntax.Errors, the spec has mistakes.
func Module(p *resolve.Program, main *resolve.Module, actions, properties []string) (*core.Program, error) {
	return program(p.With(main, actions, properties))
}

// ForTests makes a program of tests. They are its conditions.
func ForTests(p *resolve.Program, main *resolve.Module, tests []string) (*core.Program, error) {
	return program(p.WithTests(main, tests))
}

func program(p *resolve.Program, err error) (*core.Program, error) {
	if err != nil {
		return nil, err
	}
	info, err := types.Check(p)
	if err != nil {
		return nil, err
	}
	return lower.Program(p, info)
}

// Tests returns the names of the tests of a module. These are the definitions with a name that match accepts, whatever they start with. The others are the names of those that are
// no tests, since they are temporal, or have parameters or no Boolean value. If the error is of the type syntax.Errors, the spec has mistakes.
func Tests(p *resolve.Program, main *resolve.Module, match func(name string) bool) (tests, others []string, err error) {
	info, err := types.Check(p)
	if err != nil {
		return nil, nil, err
	}
	if err := lower.Check(p, info); err != nil {
		return nil, nil, err
	}
	for _, o := range main.Operators() {
		switch {
		case !match(o.Name):
		case o.Decl.Qualifier != "temporal" && info.Decls[o.Decl].Kind == syntax.BoolType:
			tests = append(tests, o.Name)
		default:
			others = append(others, o.Name)
		}
	}
	return tests, others, nil
}
