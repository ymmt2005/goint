package search

import (
	"errors"
	"fmt"

	"github.com/ymmt2005/goint/internal/temporal"
)

// Decide returns a behavior for which a formula is false, or nil if it is true for all behaviors of the graph. It has checked the answer. If stop returns an error, it gives up with it. The error is a temporal.ErrTooLarge if there is no answer because of a limit.
// For a limit that is not in this package, there is DecideAgain.
func Decide(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop) (*temporal.Loop, error) {
	return DecideAgain(g, f, stop, isTooLarge)
}

func isTooLarge(err error) bool { return errors.Is(err, temporal.ErrTooLarge) }

// DecideAgain is Decide if stop has a limit for the memory. After each turn without an answer, it calls again with the error, also if the way only waits for its next turn. again returns true if this was a limit, and then stop must be ready for the next turn. This is also so for a temporal.ErrTooLarge, since the memory can have come to its limit just before.
func DecideAgain(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again func(error) bool) (*temporal.Loop, error) {
	return usualRounds.decide(usualLimits, ways, g, f, stop, again)
}

// way is a way to search.
type way struct {
	order order
	// plain says that the search skips nothing: it splits a problem that is too large as long as there is a formula with cases, and solves all of them.
	plain bool
}

// ways are the ways to search. The first one guesses which order of the cases is the better one, and the others always take the same. All that are not plain skip most cases of a problem that is too large, to come to the next goal.
// By Theorem 6 in docs/temporal.md, goint has each answer that one of them alone has. Before you take one away or change how it guesses, prove that this loses no answer that the others do not have.
var ways = []way{{order: undecided}, {order: settleLast}, {order: casesFirst}, {order: settleLast, plain: true}, {order: casesFirst, plain: true}}

// rounds say how much work each turn gets, in questions to stop. A question stands for 0.05 to 0.1 ms in most searches, and for some ms if there are very many large cases.
type rounds struct {
	// first and second are for the first way that is not out, which most often is the best one. After that, it is four times as much in each round.
	first, second int
	// share is by how much the turns of the other ways are smaller.
	share int
}

// usualRounds have a first round of about a second, so that an easy way does not have to wait long for a hard one. Most properties need less than that, and nearly all others less than the second one of some 15 seconds.
// These are from a comparison of thousands of properties. A shorter first round makes more of them begin again.
var usualRounds = rounds{first: 1 << 14, second: 1 << 18, share: 16}

// errRound is the error of a turn that has used up its work. It is no temporal.ErrTooLarge, since the search would take that for a limit of one order, and go on.
var errRound = errors.New("the work of this round is done")

// decide is DecideAgain with any limits, ways and rounds. Without an answer, the error is that of the first way that came to a limit. See "Turns" in docs/temporal.md.
func (r rounds) decide(l limits, ways []way, g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again func(error) bool) (*temporal.Loop, error) {
	var first error
	for work := r.first; ; work = max(r.second, 4*work) {
		var next []way
		for i, w := range ways {
			some := inRound(stop, work/r.share)
			switch {
			case len(next) == 0 && i == len(ways)-1:
				// Nobody else waits.
				some = stop
			case len(next) == 0:
				some = inRound(stop, work)
			}
			loop, err := l.turn(w, g, f, some)
			if err == nil {
				return loop, nil
			}
			if errors.Is(err, errRound) {
				// For again, this is a limit like any other. Only the search must not see it as one.
				next, err = append(next, w), fmt.Errorf("%w for this round", temporal.ErrTooLarge)
			} else if first == nil {
				first = err
			}
			if !again(err) {
				return nil, err
			}
		}
		if len(next) == 0 {
			return nil, first
		}
		ways = next
	}
}

// inRound returns a stop that also ends after some work. A large block of memory is work, too.
func inRound(stop temporal.Stop, work int) temporal.Stop {
	return func(bytes int) error {
		if work -= 1 + bytes>>16; work < 0 {
			return errRound
		}
		return stop(bytes)
	}
}

// turn decides a formula with only one way.
func (l limits) turn(w way, g *temporal.Graph, f *temporal.Formula, stop temporal.Stop) (*temporal.Loop, error) {
	return temporal.Decide(g, f, stop, func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
		return l.search(w, g, f, stop, prove)
	})
}
