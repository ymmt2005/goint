// Package search looks for a behavior that breaks a temporal property, or for a proof that there is none. docs/temporal.md has the method.
//
// Nobody has to trust it: with temporal.Decide, package temporal checks each loop and each proof. Only if Unfair finds nothing, there is no check.
package search

import (
	"errors"
	"fmt"
	"math"
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// docs/temporal.md has these limits, too.
const (
	maxProblems = 10000
	// maxWasted is how many problems the search counts in vain, before it counts no more.
	maxWasted = 4 * maxProblems
	// maxFree is how many bits a node can have. Each one doubles the number of nodes.
	maxFree  = 16
	maxNodes = 1 << 31
	// maxTable is the size of the table of rules and their marks, in words of 8 bytes. There is a rule for each different step and each way to set the bits, so with a word of marks for each, there can be 2^26 of them.
	maxTable = 1 << 26 * (ruleWords + 1)
	// ruleWords is the size of a rule without its marks.
	ruleWords = 4
)

// Decide returns a behavior for which a formula is false, or nil if it is true for all behaviors of the graph. It has checked the answer. If stop returns an error, it gives up with it. The error is a temporal.ErrTooLarge if there is no answer because of a limit.
func Decide(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop) (*temporal.Loop, error) {
	return temporal.Decide(g, f, stop, search)
}

// search is a temporal.Search.
func search(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
	s := &searcher{terms: newTerms(), graph: g, stop: stop, prove: prove}
	first := s.problem(want{s.of(f), false})
	s.property = len(s.list)
	loop, err := s.solve(first, nil)
	if loop == nil && err == nil {
		err = s.tooLarge
	}
	return loop, err
}

type searcher struct {
	*terms
	graph *temporal.Graph
	stop  temporal.Stop
	prove func(temporal.Step) error
	// work is how much there was to do since the last question to stop.
	work int
	// problems is how many of them there were.
	problems int
	// counting says that this searcher only counts problems, and counted that somebody has counted those that it solves now. wasted is how many there were in problems that did not fit.
	counting, counted bool
	wasted            int
	// goals are the cases of the last formula that did not fit, if this is one of them.
	goals []id
	// tooLarge is the error of a problem that is too large. The others can still have a solution, but there is no proof any more.
	tooLarge error
}

// tick counts work, and asks now and then whether to stop.
func (s *searcher) tick(work int) error {
	if s.work += work; s.work < 1<<13 {
		return nil
	}
	s.work = 0
	return s.stop(0)
}

// show gives a step of the proof to the checker, if somebody wants one.
func (s *searcher) show(step temporal.Step) error {
	if s.prove == nil || s.tooLarge != nil {
		return nil
	}
	return s.prove(step)
}

// solve returns a behavior that solves a problem, or nil if there is none. notes are those of docs/temporal.md: another problem is about the solutions that also solve one of these.
func (s *searcher) solve(p problem, notes [][]want) (*temporal.Loop, error) {
	in := make(map[want]bool, len(p))
	for _, w := range p {
		in[w] = true
	}
	if err := s.tick(1 + len(p) + len(notes)); err != nil {
		return nil, err
	}
	has := func(w want) bool { return in[w] }
	if p == nil || slices.ContainsFunc(notes, func(note []want) bool { return hasAll(note, has) }) {
		return nil, s.show(temporal.Step{Rule: temporal.Never})
	}
	p, err := s.shorter(p, in)
	if err != nil {
		return nil, err
	}
	if s.problems++; s.problems > maxProblems {
		return nil, fmt.Errorf("%w: it falls into more than %d problems", temporal.ErrTooLarge, maxProblems)
	}
	// For a steady formula, cases are not necessary.
	switch i, settles, err := s.fewest(p, in, notes); {
	case err != nil:
		return nil, err
	case i >= 0:
		return s.either(p, i, notes)
	case settles:
		return s.settle(p, notes)
	}
	if on := s.steadyBelow(p); on != no {
		if err := s.show(temporal.Step{Rule: temporal.Steady, On: s.list[on].formula}); err != nil {
			return nil, err
		}
		size := len(s.list)
		for _, value := range []bool{true, false} {
			if loop, err := s.solve(s.replaceAll(p, on, value), notes); loop != nil || err != nil {
				return loop, err
			}
			// Each value gives other formulas.
			s.forget(size)
		}
		return nil, nil
	}

	l := s.layout(p)
	limit := s.limit(l)
	i := s.split(l, limit != nil)
	switch {
	case limit != nil && i < 0:
		s.tooLarge = limit
		return nil, nil
	case limit != nil && !s.counted:
		return s.large(p, i, notes, limit)
	case i >= 0:
		return s.either(p, i, notes)
	}
	return s.paths(l)
}

// large solves a problem that is too large without "either" for the formula at some place.
func (s *searcher) large(p problem, at int, notes [][]want, limit error) (*temporal.Loop, error) {
	fits, err := s.count(p, at, notes)
	if err != nil {
		return nil, err
	}
	if fits {
		s.counted = true
		defer func() { s.counted = false }()
		return s.either(p, at, notes)
	}
	s.tooLarge = limit
	// One of its cases can still have a solution, such as one of several goals. But the cases of its assumptions are most often as large as it is.
	if goals := s.goals; goals == nil || slices.Contains(goals, p[at].term) {
		s.goals = s.cases(p[at])
		defer func() { s.goals = goals }()
		return s.either(p, at, notes)
	}
	return nil, nil
}

// fewest returns the place of the formula with the fewest cases that are not done at once, without the steady ones, or -1. So what follows from the rest of the problem and from the notes comes first. in has the formulas of the problem.
// If a formula can become steady, it needs no cases. This comes last, as settles says, since each case of another formula can decide some of these.
func (s *searcher) fewest(p problem, in map[want]bool, notes [][]want) (at int, settles bool, err error) {
	// out has what no solution can have: the opposite of each formula, and the last one of a note if the problem has all others.
	out := make(map[want]bool, len(p)+len(notes))
	for _, w := range p {
		out[want{w.term, !w.value}] = true
	}
	for _, note := range notes {
		missing := 0
		var last want
		for _, w := range note {
			if !in[w] {
				missing, last = missing+1, w
			}
		}
		if missing == 1 {
			out[last] = true
		}
	}
	// left has one more than how many cases of each formula are not done, or 0 if it has none, and fewest the smallest number of them.
	left, fewest := make([]int, len(p)), math.MaxInt
	for i, w := range p {
		if s.list[w.term].steady {
			continue
		}
		cases := s.cases(w)
		if cases == nil {
			continue
		}
		left[i] = 1
		for _, c := range cases {
			if !slices.ContainsFunc(s.flat(want{c, w.value}), func(w want) bool { return out[w] }) {
				left[i]++
			}
		}
		fewest = min(fewest, left[i])
	}
	if fewest > 2 && fewest < math.MaxInt {
		if err := s.look(); err != nil {
			return -1, false, err
		}
		steady := map[id]id{}
		fewest = math.MaxInt
		for i, w := range p {
			if left[i] == 0 {
				continue
			}
			if s.settled(w.term, steady) != no {
				left[i], settles = 0, true
				continue
			}
			fewest = min(fewest, left[i])
		}
		if err := s.tick(len(steady)); err != nil {
			return -1, false, err
		}
	}
	// Without such a formula, fewest is no number in left.
	return slices.Index(left, fewest), settles, nil
}

// shorter leaves out the formulas for which the others say already that one of the cases is so. The rule "either" does this, and leaves one problem. in has the formulas of the problem.
func (s *searcher) shorter(p problem, in map[want]bool) (problem, error) {
	kept := make(problem, 0, len(p))
	for _, w := range p {
		cases := s.cases(w)
		if err := s.tick(1 + len(cases)); err != nil {
			return nil, err
		}
		if !slices.ContainsFunc(cases, func(c id) bool { return hasAll(s.flat(want{c, w.value}), func(w want) bool { return in[w] }) }) {
			kept = append(kept, w)
			continue
		}
		delete(in, w)
		if err := s.show(temporal.Step{Rule: temporal.Either, On: s.list[w.term].formula}); err != nil {
			return nil, err
		}
	}
	return kept, nil
}

// count reports whether few enough problems are left if "either" goes on from here, until each of them is small enough or cannot be split. This usually takes far less time than to look for their solutions.
func (s *searcher) count(p problem, at int, notes [][]want) (fits bool, err error) {
	if s.wasted > maxWasted {
		return false, nil
	}
	c := *s
	c.counting, c.counted, c.prove = true, true, nil
	_, err = c.either(p, at, notes)
	if errors.Is(err, temporal.ErrTooLarge) {
		s.wasted += c.problems - s.problems
		return false, nil
	}
	return err == nil, err
}

// limit returns an error if a problem needs too many bits.
func (s *searcher) limit(l *layout) error {
	if free := len(l.parts); free > maxFree || s.size(free) >= maxNodes {
		return fmt.Errorf("%w: it needs %d bits for each state", temporal.ErrTooLarge, free)
	}
	return nil
}

// size returns the number of nodes with some free bits.
func (s *searcher) size(free int) float64 { return math.Ldexp(float64(s.graph.Len()), free) }

// either solves a problem with the rule "either" for the formula at some place.
func (s *searcher) either(p problem, at int, notes [][]want) (*temporal.Loop, error) {
	if err := s.show(temporal.Step{Rule: temporal.Either, On: s.list[p[at].term].formula}); err != nil {
		return nil, err
	}
	next, notes := slices.Clone(p), slices.Clone(notes)
	for _, c := range s.cases(p[at]) {
		next[at].term = c
		if loop, err := s.solve(s.problem(next...), notes); loop != nil || err != nil {
			return loop, err
		}
		notes = append(notes, s.flat(next[at]))
	}
	return nil, nil
}

// split returns the place of a steady formula for which "either" is better than "choose", or -1. If the problem is too large, this is the one with which the fewest problems will be left, by a rough estimate.
func (s *searcher) split(l *layout, tooLarge bool) int {
	free := len(l.parts)
	if free == 0 {
		return -1
	}

	// users says how many formulas of the problem need each bit.
	users := make([]int, free)
	needs := make([][]int, len(l.problem))
	for i, w := range l.problem {
		needs[i] = l.needs(w.term)
		for _, n := range needs[i] {
			users[n]++
		}
	}
	best, fewest := -1, s.size(free)
	if tooLarge {
		fewest = math.Inf(1)
	}
	for i, w := range l.problem {
		if !s.list[w.term].steady {
			continue
		}
		// These are what the other formulas need.
		others := 0
		for _, n := range needs[i] {
			users[n]--
		}
		for _, u := range users {
			if u > 0 {
				others++
			}
		}
		// These are sums for all cases: how many of the bits they do not need, and how many nodes they have.
		less, sum := 0, 0.0
		cases := s.cases(w)
		for _, c := range cases {
			f := others
			for _, n := range l.needs(c) {
				if users[n] == 0 {
					f++
				}
			}
			less, sum = less+free-f, sum+s.size(f)
		}
		for _, n := range needs[i] {
			users[n]++
		}
		switch {
		case cases == nil:
		case tooLarge:
			if less == 0 {
				continue
			}
			// If all cases and all splits were like the average, there would be e^all problems.
			splits := math.Ceil(float64(max(free-maxFree, 1)*len(cases)) / float64(less))
			if all := splits * math.Log(float64(len(cases))); all < fewest {
				best, fewest = i, all
			}
		case sum < fewest:
			best, fewest = i, sum
		}
	}
	return best
}

// paths looks for a behavior that solves a problem, with the nodes.
func (s *searcher) paths(l *layout) (*temporal.Loop, error) {
	if s.counting {
		return nil, nil
	}
	n, err := s.nodes(l)
	if errors.Is(err, temporal.ErrTooLarge) {
		s.tooLarge = err
		return nil, nil
	}
	if err == nil {
		err = n.search()
	}
	if err != nil || !n.found {
		return nil, err
	}
	return n.loop()
}
