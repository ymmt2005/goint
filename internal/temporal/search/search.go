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

// limits are those of a search.
type limits struct {
	// problems is how many of them the search tries to solve. It counts up to four times as many in vain, before it counts no more.
	problems int
	// free is how many bits a node can have. Each one doubles the number of nodes.
	free int
	// table is the size of the table of rules and their marks, in words of 8 bytes. There is a rule for each different step and each way to set the bits.
	table int
}

// usualLimits are also in docs/temporal.md, and so is maxNodes. With a word of marks for each rule, there can be 2^26 rules.
var usualLimits = limits{problems: 10_000, free: 16, table: 1 << 26 * (ruleWords + 1)}

const (
	maxNodes = 1 << 31
	// ruleWords is the size of a rule without its marks.
	ruleWords = 4
)

func newSearcher(g *temporal.Graph, stop temporal.Stop) *searcher {
	return &searcher{terms: newTerms(), graph: g, stop: stop, limits: usualLimits, mattered: &mattered{}}
}

// search is a temporal.Search with one way. It also returns what mattered.
func (l limits) search(w way, g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, mattered, error) {
	s := newSearcher(g, stop)
	s.prove, s.limits, s.order, s.plain = prove, l, w.order, w.plain
	first := s.problem(want{s.of(f), false})
	s.property = len(s.list)
	if w.order == undecided {
		if loop, err := s.quick(first); loop != nil || err != nil {
			return loop, *s.mattered, err
		}
	}
	loop, err := s.solve(first, nil)
	if loop == nil && err == nil {
		err = s.tooLarge
	}
	return loop, *s.mattered, err
}

const (
	// firstBudget is the first one that better gives to an order.
	firstBudget = 1 << 14
	// smallPart is which part of the budget quick needs at most for the nodes of one problem.
	smallPart = 32
)

// quick looks for a solution in the small problems only, with a fixed budget. A violation is often in one of them, and the search for a proof can have to go through a large problem before. Without the limit for each problem, the first large one would take the whole budget.
// The numbers are from a comparison of thousands of properties: go run ./benchmark -against.
func (s *searcher) quick(p problem) (*temporal.Loop, error) {
	for _, budget := range []int{1 << 14, 1 << 19} {
		for _, o := range []order{settleLast, casesFirst} {
			c, left, size := *s, budget, len(s.list)
			c.order, c.budget, c.prove, c.small = o, &left, nil, float64(budget/smallPart)
			loop, err := c.solve(p, nil)
			s.forget(size)
			switch {
			case loop != nil:
				return loop, nil
			case err == nil && !c.skipped:
				// There is no solution, or a problem is too large, and that does not change.
				return nil, nil
			case err != nil && !errors.Is(err, errSpent) && !errors.Is(err, temporal.ErrTooLarge):
				return nil, err
			}
		}
	}
	return nil, nil
}

// errSpent is the error of an attempt that has used up its budget.
var errSpent = errors.New("the budget is spent")

type searcher struct {
	*terms
	graph *temporal.Graph
	stop  temporal.Stop
	prove func(temporal.Step) error
	// work is how much there was to do since the last question to stop.
	work int
	// budget is how much more an attempt can do, if there is a limit.
	budget *int
	// small is how many nodes a problem can have for quick, or 0 without a limit. skipped says that one had more.
	small   float64
	skipped bool
	limits  limits
	// problems is how many of them there were.
	problems int
	// order says which cases come first in the current problem and all that it falls into, once this makes a difference. fewest notes when it does.
	order order
	// counting says that this searcher only counts problems, and counted that somebody has counted those that it solves now. wasted is how many there were in problems that did not fit.
	counting, counted bool
	wasted            int
	// plain is that of the way. Only skipsNothing reads it.
	plain bool
	// mattered is the same one in all copies of a searcher.
	mattered *mattered
	// goals are the cases of the last formula that did not fit, if this is one of them.
	goals []id
	// tooLarge is the error of a problem that is too large. The others can still have a solution, but there is no proof any more.
	tooLarge error
}

// skipsNothing reports whether the way is plain, and notes that this matters.
func (s *searcher) skipsNothing() bool {
	s.mattered.plain = true
	return s.plain
}

// tick counts work, and asks now and then whether to stop.
func (s *searcher) tick(work int) error {
	if s.budget != nil {
		if *s.budget -= work; *s.budget < 0 {
			return errSpent
		}
	}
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
	if err := s.tick(1 + len(p) + len(notes)); err != nil {
		return nil, err
	}
	s.sets.in.fill(p)
	if p == nil || slices.ContainsFunc(notes, func(note []want) bool { return hasAll(note, s.sets.in.has) }) {
		return nil, s.show(temporal.Step{Rule: temporal.Never})
	}
	p, err := s.shorter(p)
	if err != nil {
		return nil, err
	}
	if s.problems++; s.problems > s.limits.problems {
		return nil, fmt.Errorf("%w: it falls into more than %d problems", temporal.ErrTooLarge, s.limits.problems)
	}
	// For a steady formula, cases are not necessary.
	i, settles, differs, err := s.fewest(p, notes)
	switch {
	case err != nil:
		return nil, err
	case differs && s.order == undecided:
		o, loop, err := s.better(p, i < 0, notes)
		if loop != nil || err != nil || o == undecided {
			return loop, err
		}
		s.order = o
		defer func() { s.order = undecided }()
		// Now this formula can be another one.
		if i, settles, _, err = s.fewest(p, notes); err != nil {
			return nil, err
		}
	}
	switch {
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
	i = s.split(l, limit != nil)
	switch {
	case limit != nil && i < 0:
		s.tooLarge = limit
		return nil, nil
	case limit != nil && !s.counted && !s.skipsNothing():
		return s.large(p, i, notes, limit)
	case i >= 0:
		return s.either(p, i, notes)
	}
	loop, err := s.paths(l)
	if !errors.Is(err, temporal.ErrTooLarge) {
		return loop, err
	}
	if s.skipsNothing() {
		// Only now it is known how many different steps there are.
		if i := s.split(l, true); i >= 0 {
			return s.either(p, i, notes)
		}
	}
	s.tooLarge = err
	return nil, nil
}

// large solves a problem that is too large without "either" for the formula at some place.
func (s *searcher) large(p problem, at int, notes [][]want, limit error) (*temporal.Loop, error) {
	fits, err := s.count(func(c *searcher) error {
		_, err := c.either(p, at, notes)
		return err
	})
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

// fewest returns the place of the formula with the fewest cases that are not done at once, without the steady ones, or -1. So what follows from the rest of the problem and from the notes comes first.
// If s.order is casesFirst, it is the one of them that demands the most. Otherwise, formulas that can become steady do not count: settles says that there are such formulas, and with no place, that nothing else is left.
// differs says that the two orders begin with different formulas.
func (s *searcher) fewest(p problem, notes [][]want) (at int, settles, differs bool, err error) {
	// out has what no solution can have: the opposite of each formula, and the last one of a note if the problem has all others.
	s.sets.in.fill(p)
	s.sets.out.empty()
	for _, w := range p {
		s.sets.out.add(want{w.term, !w.value})
	}
	for _, note := range notes {
		missing := 0
		var last want
		for _, w := range note {
			if !s.sets.in.has(w) {
				missing, last = missing+1, w
			}
		}
		if missing == 1 {
			s.sets.out.add(last)
		}
	}
	// left has how many cases of each formula are not done, or -1 if it has none.
	left := make([]int, len(p))
	// demands is how many formulas all cases of each one have together.
	demands := make([]int, len(p))
	for i, w := range p {
		left[i] = -1
		if s.list[w.term].steady {
			continue
		}
		cases := s.cases(w)
		if cases == nil {
			continue
		}
		left[i] = 0
		for _, c := range cases {
			all := s.flat(want{c, w.value})
			demands[i] += len(all)
			if !slices.ContainsFunc(all, s.sets.out.has) {
				left[i]++
			}
		}
	}
	// With one case or none, the problem only gets smaller, and this can decide other formulas. A single free bit is cheaper than a look at the graph.
	at = least(left)
	bits := 0
	for i, w := range p {
		if left[i] < 0 && s.costs(w) {
			bits++
		}
	}
	if at < 0 && bits == 1 {
		s.mattered.looked = true
	}
	if at >= 0 && left[at] < 2 || at < 0 && (bits == 0 || bits == 1 && s.lasting == nil) {
		return at, false, false, nil
	}
	if err := s.look(); err != nil {
		return -1, false, false, err
	}
	steady, others := map[id]id{}, slices.Clone(left)
	for i, w := range p {
		if s.costs(w) && s.settled(w.term, steady) != no {
			settles, others[i] = true, -1
		}
	}
	// What demands the most can decide the most.
	most := least(left)
	for i, n := range left {
		if most >= 0 && n == left[most] && demands[i] > demands[most] {
			most = i
		}
	}
	at = least(others)
	if differs = at != most; differs {
		s.mattered.order = true
	}
	if s.order == casesFirst {
		at = most
	}
	return at, settles, differs, s.tick(len(p) + len(steady))
}

// least returns the place of the smallest number that is not negative, or -1.
func least(numbers []int) int {
	at := -1
	for i, n := range numbers {
		if n >= 0 && (at < 0 || n < numbers[at]) {
			at = i
		}
	}
	return at
}

// order says what comes first if some formulas with cases can become steady, and others cannot. The number of problems can depend on it very much, since the cases of one formula often decide others:
//   - "At most one crashes" together with always(up(p)) implies always(not(late(p))) for each process, if a process can be late again and again. The second one needs cases, and the one in which some process crashes leaves only a few of the first one. If that were steady from the start, nothing would connect the two, and there would be 2^n problems.
//   - "All crash or none does" together with always(not(late(p))) or always(eventually(gets(p))) for each process that stays up. The first one can become steady, but its two cases decide all others.
type order int

const (
	undecided order = iota
	// settleLast begins with the cases of those that cannot. Then the others need no cases at all.
	settleLast
	// casesFirst makes no difference between them. This is better if the cases of the others decide many formulas.
	casesFirst
)

// better returns the order with which a problem takes less work, or a behavior that solves it. If a proof is too large with both orders, it returns undecided. Nobody can tell the work without trying. So both orders get the same budget, which
// grows until one of them can do with it. So this takes only some times as much as the better order alone. settles says that settleLast needs no cases now.
func (s *searcher) better(p problem, settles bool, notes [][]want) (order, *temporal.Loop, error) {
	if s.counting {
		return settleLast, nil, nil
	}
	// try returns an attempt, whether it has seen all problems, and the error that says why there is no answer.
	try := func(o order, budget int, counting bool) (c searcher, all bool, loop *temporal.Loop, err error) {
		c = *s
		defer s.forget(len(s.list))
		c.order, c.budget, c.prove, c.tooLarge = o, &budget, nil, nil
		c.counting, c.counted = counting, counting
		loop, err = c.solve(p, notes)
		if all = loop == nil && err == nil; all {
			err = c.tooLarge
		}
		return c, all, loop, err
	}
	if settles {
		// Most often, one problem is left, and there is nothing to compare.
		if _, _, _, err := try(settleLast, math.MaxInt, true); !errors.Is(err, temporal.ErrTooLarge) {
			return settleLast, nil, err
		}
	}
	proofs, loops := []order{settleLast, casesFirst}, []order{settleLast, casesFirst}
	var limit error
	// seen is the attempt with the fewest problems that has seen everything but problems that are too large.
	var seen *searcher
	for budget := firstBudget; len(loops) > 0 && (len(proofs) > 0 || seen == nil); budget *= 2 {
		for _, o := range slices.Clone(proofs) {
			switch _, _, _, err := try(o, budget, true); {
			case errors.Is(err, temporal.ErrTooLarge):
				proofs = slices.DeleteFunc(proofs, func(p order) bool { return p == o })
			case !errors.Is(err, errSpent):
				return o, nil, err
			}
		}
		// If there is a solution, it can be in one of the first problems, however many or large the others are.
		for _, o := range slices.Clone(loops) {
			switch c, all, loop, err := try(o, budget, false); {
			case errors.Is(err, temporal.ErrTooLarge):
				loops, limit = slices.DeleteFunc(loops, func(l order) bool { return l == o }), err
				if all && (seen == nil || c.problems < seen.problems) {
					seen = &c
				}
			case !errors.Is(err, errSpent):
				return o, loop, err
			}
		}
	}
	if seen != nil {
		// The next problems can still have a solution.
		s.problems, s.tooLarge, limit = seen.problems, seen.tooLarge, nil
	}
	return undecided, nil, limit
}

// shorter leaves out the formulas for which the others say already that one of the cases is so. The rule "either" does this, and leaves one problem.
func (s *searcher) shorter(p problem) (problem, error) {
	s.sets.in.fill(p)
	kept := make(problem, 0, len(p))
	for _, w := range p {
		cases := s.cases(w)
		if err := s.tick(1 + len(cases)); err != nil {
			return nil, err
		}
		if !slices.ContainsFunc(cases, func(c id) bool { return hasAll(s.flat(want{c, w.value}), s.sets.in.has) }) {
			kept = append(kept, w)
			continue
		}
		s.sets.in.remove(w)
		if err := s.show(temporal.Step{Rule: temporal.Either, On: s.list[w.term].formula}); err != nil {
			return nil, err
		}
	}
	return kept, nil
}

// count reports whether a part of the search stays below the limit on problems, until each of them is small enough or cannot be split. This usually takes far less time than to look for their solutions.
func (s *searcher) count(run func(c *searcher) error) (fits bool, err error) {
	// Counting has to end, too.
	if s.wasted > 4*s.limits.problems {
		return false, nil
	}
	c := *s
	c.counting, c.counted, c.prove = true, true, nil
	err = run(&c)
	if errors.Is(err, temporal.ErrTooLarge) {
		s.wasted += c.problems - s.problems
		return false, nil
	}
	return err == nil, err
}

// limit returns an error if a problem needs too many bits.
func (s *searcher) limit(l *layout) error {
	if free := len(l.parts); free > s.limits.free || s.size(free) >= maxNodes {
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

// split returns the place of a steady formula for which "either" is better than "choose", or -1. "Choose" does the work before the cases only once, but the cases can need fewer bits, as in S.forall(p => eventually(always(asks(p) implies eventually(gets(p))))), in which each p has a bit of its own. If the problem is too large, this is the one with which the fewest problems will be left, by a rough estimate.
func (s *searcher) split(l *layout, tooLarge bool) int {
	free := len(l.parts)
	if free == 0 && !tooLarge {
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
				if !s.skipsNothing() {
					continue
				}
				// None of these cases is smaller, but one of their own cases can be.
				less = 1
			}
			// If all cases and all splits were like the average, there would be e^all problems.
			splits := math.Ceil(float64(max(free-s.limits.free, 1)*len(cases)) / float64(less))
			if all := splits * math.Log(float64(len(cases))); all < fewest {
				best, fewest = i, all
			}
		case sum < fewest:
			best, fewest = i, sum
		}
	}
	return best
}

// paths looks for a behavior that solves a problem, with the nodes. It returns a temporal.ErrTooLarge if they need too large a table.
func (s *searcher) paths(l *layout) (*temporal.Loop, error) {
	size := s.size(len(l.parts))
	switch {
	case s.counting && s.budget != nil:
		if *s.budget -= int(size); *s.budget < 0 {
			return nil, errSpent
		}
		return nil, nil
	case s.counting:
		return nil, nil
	case s.small > 0 && size > s.small:
		s.skipped = true
		return nil, nil
	case s.budget != nil && size/16 > float64(*s.budget):
		// The search can end long before it has seen all nodes. But the table for them takes some time, too.
		return nil, errSpent
	}
	n, err := s.nodes(l)
	if err == nil {
		err = n.search()
	}
	if err != nil || !n.found {
		return nil, err
	}
	return n.loop()
}
