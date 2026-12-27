package check

import (
	"errors"
	"slices"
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
	// traces are those that need explanations when the search is over.
	traces []*storedTrace
	// late makes the explainer stop. A search that is full still has to explain what it found.
	late atomic.Bool
}

// storedTrace is a trace with the places of its states in the store.
type storedTrace struct {
	*Trace
	refs []ref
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

func (s *search) explainStep(err error, action int, from exec.State) error {
	return s.explain(err, func(x *exec.Explainer) error {
		return x.StepMistake(action, from)
	})
}

// trace returns the way to a state. Its steps follow when the search is over.
func (s *search) trace(r ref) *Trace {
	t := &storedTrace{Trace: &Trace{Vars: s.model.Vars}}
	row := make([]uint32, len(s.model.Vars))
	for r != noRef {
		st := make(exec.State, len(s.model.Vars))
		s.store.read(r, st, row)
		t.States = append(t.States, st)
		t.refs = append(t.refs, r)
		r, _ = s.store.origin(r)
	}
	slices.Reverse(t.States)
	slices.Reverse(t.refs)
	s.traces = append(s.traces, t)
	return t.Trace
}

// explainTraces sets the steps of all traces.
func (s *search) explainTraces() {
	if len(s.traces) == 0 {
		return
	}
	x := s.explainer()
	// Traces often begin with the same steps.
	known := map[ref][]exec.Event{}
	for _, t := range s.traces {
		action, from := Init, exec.State(nil)
		for i, to := range t.States {
			r := t.refs[i]
			events, ok := known[r]
			if !ok && !s.late.Load() {
				_, branch := s.store.origin(r)
				events = x.Step(action, branch, from, to)
				known[r] = events
			}
			t.Steps = append(t.Steps, events)
			action, from = Step, to
		}
	}
}
