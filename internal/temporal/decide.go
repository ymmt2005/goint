package temporal

import (
	"errors"
	"fmt"
)

// ErrTooLarge is the error of a search for a property that needs too many problems, bits, nodes or different steps. docs/temporal.md has the limits.
var ErrTooLarge = errors.New("the temporal property is too large")

// Search looks for a behavior for which a formula is false. If there is none, it gives prove the steps of a proof. A slice in a step is valid only during the call.
type Search func(g *Graph, f *Formula, stop func() error, prove func(Step) error) (*Loop, error)

// Decide returns a behavior for which a formula is false, or nil if it is true for all behaviors of the graph. It has checked the answer, and trusts nothing that the search says. If stop returns an error, it gives up with it.
func Decide(g *Graph, f *Formula, stop func() error, search Search) (*Loop, error) {
	var stopped error
	// ask gives the same error again after the first one.
	ask := func() error {
		if stopped == nil {
			stopped = stop()
		}
		return stopped
	}
	// wrong says whose mistake an error of a checker is.
	wrong := func(err error) error {
		if err == nil || stopped != nil {
			return err
		}
		return fmt.Errorf("goint has found an answer that is wrong. This is a bug of goint: %w", err)
	}
	c := NewChecker(g, f, ask)
	loop, err := search(g, f, ask, func(s Step) error { return wrong(c.Step(s)) })
	switch {
	case err != nil:
		return nil, err
	case loop != nil:
		err = wrong(loop.Check(g, f, ask))
	default:
		err = wrong(c.Done())
	}
	if err != nil {
		return nil, err
	}
	return loop, nil
}
