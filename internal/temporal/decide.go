package temporal

import (
	"errors"
	"fmt"
	"unsafe"
)

// ErrTooLarge is the error of a search for a property that needs too many problems, bits, nodes or different steps. docs/temporal.md has the limits.
var ErrTooLarge = errors.New("the temporal property is too large")

// Stop returns an error if a search or a checker must end. It gets the size of the next large block of memory that they need, or 0. A system can refuse such a block, and that would be the end of the whole
// program. So whoever limits the memory has to know of it before.
type Stop func(bytes int) error

// Room asks for some bytes before somebody allocates them, if they are many. Small blocks are up to whoever watches the memory.
func (stop Stop) Room(bytes int) error {
	if bytes < LargeBlock {
		return nil
	}
	return stop(bytes)
}

// Append is append for a list that can get long. It asks for room before the list grows. If there is none, it returns no list.
func Append[T any](stop Stop, list []T, more ...T) ([]T, error) {
	if n := len(list) + len(more); n > cap(list) {
		// A long list grows by a quarter.
		if err := stop.Room(max(n, cap(list)+cap(list)/4) * int(unsafe.Sizeof(*new(T)))); err != nil {
			return nil, err
		}
	}
	return append(list, more...), nil
}

// LargeBlock is the size from which on a block is large.
const LargeBlock = 1 << 20

// Search looks for a behavior for which a formula is false. If there is none, it gives prove the steps of a proof. A slice in a step is valid only during the call.
type Search func(g *Graph, f *Formula, stop Stop, prove func(Step) error) (*Loop, error)

// Decide returns a behavior for which a formula is false, or nil if it is true for all behaviors of the graph. It has checked the answer, and trusts nothing that the search says. If stop returns an error, it gives up with it.
func Decide(g *Graph, f *Formula, stop Stop, search Search) (*Loop, error) {
	var stopped error
	// ask gives the same error again after the first one.
	ask := func(bytes int) error {
		if stopped == nil {
			stopped = stop(bytes)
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
	// It has the same value for all behaviors. A loop is checked with the property itself.
	simpler, err := settled(g, f, ask)
	if err != nil {
		return nil, err
	}
	c := NewChecker(g, simpler, ask)
	loop, err := search(g, simpler, ask, func(s Step) error { return wrong(c.Step(s)) })
	if err == nil {
		// The checker cannot go on after this, so what it says does not count.
		err = stopped
	}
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
