package conformance

import (
	"errors"
	"slices"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// Evaluate returns what goint gives for each name: a value, or an error of the evaluator.
func Evaluate(v *specgen.Values) (map[string]any, error) {
	p, m, err := specgen.Load(map[string]string{"main.qnt": v.Text})
	if err != nil {
		return nil, err
	}
	return EvaluateIn(p, m, []string{"init"}, v.Names, exec.Options{})
}

// EvaluateIn does it for definitions of a module, in the first state of an initial action. There can be none.
func EvaluateIn(p *resolve.Program, m *resolve.Module, init, names []string, o exec.Options) (map[string]any, error) {
	program, err := compile.Values(p, m, init, names)
	if err != nil {
		return nil, err
	}
	model, err := exec.New(program, o)
	if err != nil {
		return nil, err
	}
	w := model.Worker(new(atomic.Bool))
	var state exec.State
	if len(init) > 0 {
		for _, b := range model.Branches(0) {
			if err := w.Next(b, nil, func(s exec.State) { state = slices.Clone(s) }); err != nil {
				return nil, err
			}
		}
	}
	out := map[string]any{}
	for i, n := range names {
		x, err := w.Eval(len(init)+i, state)
		if e := (*value.Error)(nil); errors.As(err, &e) {
			out[n] = e
		} else if err != nil {
			return nil, err
		} else {
			out[n] = x
		}
	}
	return out, nil
}
