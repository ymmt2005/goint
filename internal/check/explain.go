package check

import (
	"errors"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
)

// explaining is what a search needs to say what happened in a step. The search itself does not
// note that. So this runs some steps again, with an exec.Explainer.
type explaining struct {
	program *core.Program
	// off is that of the search, since both must have the same branches.
	off exec.Optimization
	// x is nil until something needs it.
	x *exec.Explainer
	// ends are those of the traces that the search has to find when it is over.
	ends []*end
	// late makes the explainer stop. A search that is full still has to explain what it found.
	late atomic.Bool
}

// explainer returns the explainer.
func (e *explaining) explainer() *exec.Explainer {
	if e.x == nil {
		m, err := exec.New(e.program, exec.Options{Explain: true, Off: e.off})
		if err != nil {
			panic("goint: the spec compiles only once: " + err.Error())
		}
		e.x = m.Explainer(&e.late)
	}
	return e.x
}

// explain returns an error again with its place in the source. run must run into it once more.
func (s *search) explain(err error, run func(x *exec.Explainer) error) error {
	again := run(s.explainer())
	// The texts are the same if nothing has stopped the explainer.
	if m := (*exec.Mistake)(nil); errors.As(again, &m) && m.Err.Error() == err.Error() {
		return m
	}
	return err
}

func (s *search) explainStep(err error, action, branch int, from exec.State) error {
	return s.explain(err, func(x *exec.Explainer) error {
		return x.StepMistake(action, branch, from)
	})
}

// explainTo returns what happens in the branch of an action that leads from one state to another, or nil if the context has ended.
func (s *search) explainTo(condition, branch int, from, to exec.State) []exec.Event {
	if s.late.Load() {
		return nil
	}
	return s.explainer().Step(condition, branch, from, to)
}
