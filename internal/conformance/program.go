package conformance

import (
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
)

// Program compiles a module with the actions init and step. The properties are the conditions after these.
func Program(p *resolve.Program, module string, properties ...string) (*core.Program, error) {
	m, err := p.Main(module)
	if err != nil {
		return nil, err
	}
	return compile.Module(p, m, []string{"init", "step"}, properties)
}

// Conditions returns the numbers of n properties in a program, from the given one on. The first property is 0.
func Conditions(from, n int) (out []int) {
	for i := range n {
		out = append(out, 2+from+i)
	}
	return out
}
