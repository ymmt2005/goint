package search

import (
	"errors"
	"fmt"

	"github.com/ymmt2005/goint/internal/temporal"
)

// Decide returns a behavior for which a formula is false, or nil if it is true for all behaviors of the graph. It has checked the answer. If stop returns an error, it gives up with it. The error is a temporal.ErrTooLarge if there is no answer because of a limit.
// For a limit that is not in this package, there is DecideAgain.
func Decide(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop) (*temporal.Loop, error) {
	return DecideAgain(g, f, stop, atLimits)
}

// atLimits is an Again without a limit for the memory.
func atLimits(err error, _ bool) bool { return isTooLarge(err) }

func isTooLarge(err error) bool { return errors.Is(err, temporal.ErrTooLarge) }

// Again gets the error of each turn that ends without an answer. It returns true if this was a limit, and then stop must be ready to go on. This is also so for a temporal.ErrTooLarge, since the memory can have come to its limit just before.
// If out is false, the way that had the turn gets another one, so the error says nothing about the property. The first way can be in a pause meanwhile, and hold memory.
type Again func(err error, out bool) bool

// DecideAgain is Decide if stop has a limit for the memory.
func DecideAgain(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again Again) (*temporal.Loop, error) {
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

// rounds say how much work each way gets, see costOf. A question stands for 0.05 to 0.1 ms in most searches, and for some ms if there are very many large cases.
type rounds struct {
	// first and second are for the first way that is not out, which most often is the best one: all its work until the end of this round. After that, it is four times as much in each round.
	first, second int
	// share is by how much a turn of another way is smaller.
	share int
}

// usualRounds have a first round of about a second, so that an easy way does not have to wait long for a hard one. Most properties need less than that, and nearly all others less than the second one of some 15 seconds.
// These are from a comparison of thousands of properties. A shorter first round makes more of them begin again.
var usualRounds = rounds{first: 1 << 14, second: 1 << 18, share: 16}

// errRound is the error of a turn that has used up its work. It is no temporal.ErrTooLarge, since the search would take that for a limit of one order, and go on.
var errRound = errors.New("the work of this round is done")

// costOf is the work that a question to stop stands for. A large block of memory is work, too.
func costOf(bytes int) int { return 1 + bytes>>16 }

// inRound returns a stop that also ends after some work.
func inRound(stop temporal.Stop, work int) temporal.Stop {
	return func(bytes int) error {
		if work -= costOf(bytes); work < 0 {
			return errRound
		}
		return stop(bytes)
	}
}

// decide is DecideAgain with any limits, ways and rounds. Without an answer, the error is that of the first way that came to a limit. See "Turns" in docs/temporal.md.
func (r rounds) decide(l limits, ways []way, g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again Again) (*temporal.Loop, error) {
	t := turns{rounds: r, limits: l, graph: g, formula: f, stop: stop, again: again, ways: ways, pauses: true}
	for work := r.first; len(t.ways) > 0; {
		used := 0
		loop, err := l.turn(t.ways[0], g, f, func(bytes int) error {
			used += costOf(bytes)
			for used > work && len(t.ways) > 1 {
				if !t.pauses || !t.others(work) {
					return errRound
				}
				work = r.next(work)
			}
			return stop(bytes)
		})
		switch {
		case t.done:
			return t.loop, t.err
		case err == nil:
			return loop, nil
		case t.inPause != nil:
			// The first way still held its memory, so a limit says nothing about the other one. All begin this round again.
			if !again(t.inPause, false) {
				return nil, t.inPause
			}
			t.pauses, t.inPause = false, nil
		case errors.Is(err, errRound):
			if !t.goOn(errWaits, false) || !t.others(work) {
				return t.loop, t.err
			}
			work = r.next(work)
		default:
			if !t.goOn(err, true) {
				return nil, t.err
			}
			t.ways = t.ways[1:]
		}
	}
	return nil, t.limit
}

// next is the work of the next round.
func (r rounds) next(work int) int { return max(r.second, 4*work) }

// errWaits is what again gets for a way that has used up its work. For it, this is a limit like any other. Only the search must not see it as one.
var errWaits = fmt.Errorf("%w for this round", temporal.ErrTooLarge)

// turns is the state of rounds.decide.
type turns struct {
	rounds  rounds
	limits  limits
	graph   *temporal.Graph
	formula *temporal.Formula
	stop    temporal.Stop
	again   Again

	// ways are those that are not out, and limit is the error of the first one that is.
	ways  []way
	limit error
	// pauses is true if the first way pauses while the others have their turns. Otherwise, it begins again after them.
	pauses bool
	// inPause is an error of stop, or a mistake, in a turn during a pause. again knows which one it is.
	inPause error
	// done is true if loop and err are the answer.
	done bool
	loop *temporal.Loop
	err  error
}

// others gives all but the first way their turns in a round. It reports whether the first one goes on after that.
func (t *turns) others(work int) bool {
	left := t.ways[:1:1]
	for _, w := range t.ways[1:] {
		loop, err := t.limits.turn(w, t.graph, t.formula, inRound(t.stop, work/t.rounds.share))
		out := !errors.Is(err, errRound)
		switch {
		case err == nil:
			t.done, t.loop = true, loop
			return false
		case !out:
			left, err = append(left, w), errWaits
		case t.pauses && !isTooLarge(err):
			t.inPause = err
			return false
		}
		if !t.goOn(err, out) {
			return false
		}
	}
	t.ways = left
	return true
}

// goOn asks again whether the search goes on after an error, and keeps the error if it does not.
func (t *turns) goOn(err error, out bool) bool {
	if out && t.limit == nil {
		t.limit = err
	}
	if !t.again(err, out) {
		t.done, t.err = true, err
	}
	return !t.done
}

// turn decides a formula with only one way.
func (l limits) turn(w way, g *temporal.Graph, f *temporal.Formula, stop temporal.Stop) (*temporal.Loop, error) {
	return temporal.Decide(g, f, stop, func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
		return l.search(w, g, f, stop, prove)
	})
}
