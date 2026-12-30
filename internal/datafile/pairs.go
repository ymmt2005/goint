package datafile

import (
	"cmp"
	"maps"
	"math"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/check"
)

// pair is a pair of facts together with an action. A fact with itself stands for the fact alone.
type pair struct{ action, x, y uint32 }

// mutantAction is the action in a pair that stands for a mutant, which is x.
const mutantAction = math.MaxUint32

func (p pair) alone() bool { return p.x == p.y || p.action == mutantAction }

// place is a step of the graph: the number of the state that it starts from in the order of a breadth-first search, and in the lower half its place among the steps from there. So a smaller one is
// nearer to the start.
type place uint64

func placeOf(state, step int) place { return place(state)<<32 | place(step) }

func (p place) state() uint32 { return uint32(p >> 32) }
func (p place) step() uint32  { return uint32(p) }

// picker chooses histories that have each pair of facts with each action, wherever the graph has such a step.
//
// Each pair is there in the step that is nearest to the start. That is a minimum, so the workers can look for it in any order, and the result depends only on the graph.
type picker struct {
	stop  func() error
	g     *check.Graph
	names []string
	facts *facts
	// actions has a number for the action of each call.
	actions []uint32
	// before and after are the variables with facts about the state before and after a step.
	before, after []int
	// order has the states as a breadth-first search finds them. The others have an entry for each place in order: the step that leads there, and how many come before.
	order []uint32
	by    []place
	depth []uint32
	// mutants has a pair for each mutant that the step at a place is the nearest one to notice.
	mutants map[place][]pair
}

func newPicker(stop func() error, g *check.Graph, names []string) (*picker, error) {
	p := &picker{stop: stop, g: g, names: names, facts: newFacts(), mutants: map[place][]pair{}}
	for v, reads := range g.Reads {
		if reads {
			p.before = append(p.before, v)
		} else {
			// No step depends on the value before. That after a step says something about the step.
			p.after = append(p.after, v)
		}
	}
	for i, c := range g.Calls {
		// Calls are sorted by their actions.
		n := uint32(0)
		if i > 0 {
			n = p.actions[i-1]
			if g.Calls[i-1].Action != c.Action {
				n++
			}
		}
		p.actions = append(p.actions, n)
	}
	n := g.Len()
	p.order, p.by, p.depth = make([]uint32, 1, n), make([]place, 1, n), make([]uint32, 1, n)
	seen := make([]bool, n)
	seen[0] = true
	l := looks{stop: stop}
	for i := 0; i < len(p.order); i++ {
		for k, to := range g.Next(p.order[i]) {
			if err := l.look(); err != nil {
				return nil, err
			}
			if !seen[to] {
				seen[to] = true
				p.order, p.by, p.depth = append(p.order, to), append(p.by, placeOf(i, k)), append(p.depth, p.depth[i]+1)
			}
		}
	}
	return p, nil
}

// looks calls stop now and then.
type looks struct {
	stop func() error
	n    int
}

func (l *looks) look() error {
	if l.n++; l.n%1024 == 0 {
		return l.stop()
	}
	return nil
}

// eachState calls the functions that begin returns for the places of all states in order, on all cores. Each worker gets its states in ascending order. The function returns false to end its worker.
func (p *picker) eachState(begin func(worker int) func(state int) (bool, error)) error {
	workers := runtime.GOMAXPROCS(0)
	errs := make([]error, workers)
	var next atomic.Int64
	var failed atomic.Bool
	var wg sync.WaitGroup
	for w := range workers {
		wg.Go(func() {
			do := begin(w)
			const block = 64
			for !failed.Load() {
				from := int(next.Add(block)) - block
				for i := from; i < min(from+block, len(p.order)); i++ {
					ok, err := do(i)
					if err != nil {
						errs[w] = err
						failed.Store(true)
					}
					if !ok || err != nil {
						return
					}
				}
				if from+block >= len(p.order) {
					return
				}
			}
		})
	}
	wg.Wait()
	return cmp.Or(errs...)
}

// scanner finds the pairs of steps.
type scanner struct {
	*picker
	looks
	// seen has the combinations of two values that this scanner has taken apart. They cannot have a new pair.
	seen map[combination]struct{}
	// ofValue and ofCall have the facts of values and calls.
	ofValue map[part][]uint32
	ofCall  [][]uint32
	// numbers are those of the values of before in the state at, and done has the actions of its steps so far.
	at      int
	numbers []uint32
	done    []uint32
}

// part is a part of a step, and its value: a variable before the step, one after it, or the call.
type part struct{ which, value uint32 }

type combination struct {
	action uint32
	a, b   part
}

func (p *picker) scanner() *scanner {
	return &scanner{
		picker: p, looks: looks{stop: p.stop}, seen: map[combination]struct{}{}, ofValue: map[part][]uint32{}, ofCall: make([][]uint32, len(p.g.Calls)),
		at: -1, numbers: make([]uint32, len(p.before)),
	}
}

func (s *scanner) factsOf(p part) (fs []uint32, err error) {
	vars := uint32(len(s.names))
	if p.which == 2*vars {
		if s.ofCall[p.value] == nil {
			fs = []uint32{always}
			for _, a := range s.g.Calls[p.value].Data {
				if fs, err = s.facts.add(s.look, fs, a.Name, "("+a.Name+")", a.Value); err != nil {
					return nil, err
				}
			}
			s.ofCall[p.value] = fs
		}
		return s.ofCall[p.value], nil
	}
	fs, ok := s.ofValue[p]
	if !ok {
		name := s.names[p.which%vars]
		at := name
		if p.which >= vars {
			at += "'"
		}
		if fs, err = s.facts.add(s.look, nil, name, at, s.g.ValueOf(int(p.which%vars), p.value)); err != nil {
			return nil, err
		}
		s.ofValue[p] = fs
	}
	return fs, nil
}

// pairsOf calls yield for the pairs of facts of two parts. The same one can come more than once.
func (s *scanner) pairsOf(c combination, yield func(pair)) error {
	xs, err := s.factsOf(c.a)
	if err != nil {
		return err
	}
	ys, err := s.factsOf(c.b)
	if err != nil {
		return err
	}
	for i, x := range xs {
		zs := ys
		if c.a == c.b {
			zs = ys[i:]
		}
		for _, y := range zs {
			// A single value can have many facts, so this counts each pair.
			if err := s.look(); err != nil {
				return err
			}
			yield(pair{c.action, min(x, y), max(x, y)})
		}
	}
	return nil
}

// combinations calls yield for each two parts of a step. If again is true, it leaves out those that the last steps from the same state had with this action.
func (s *scanner) combinations(at place, again bool, yield func(combination) error) error {
	state := s.order[at.state()]
	next, calls := s.g.Steps(state)
	to, call := next[at.step()], calls[at.step()]
	action := s.actions[call]
	if s.at != int(at.state()) {
		s.at, s.done = int(at.state()), s.done[:0]
		for i, v := range s.before {
			_, s.numbers[i] = s.g.Value(state, v)
		}
	}
	vars := uint32(len(s.names))
	own := []part{{2 * vars, call}}
	for _, v := range s.after {
		_, n := s.g.Value(to, v)
		own = append(own, part{vars + uint32(v), n})
	}
	for i, a := range own {
		for _, b := range own[i:] {
			if err := yield(combination{action, a, b}); err != nil {
				return err
			}
		}
		for j, v := range s.before {
			if err := yield(combination{action, part{uint32(v), s.numbers[j]}, a}); err != nil {
				return err
			}
		}
	}
	// The pairs of facts about the state before are the same for each step with this action.
	if again && slices.Contains(s.done, action) {
		return s.look()
	}
	s.done = append(s.done, action)
	for i, v := range s.before {
		for j, w := range s.before[i:] {
			if err := yield(combination{action, part{uint32(v), s.numbers[i]}, part{uint32(w), s.numbers[i+j]}}); err != nil {
				return err
			}
		}
	}
	return s.look()
}

// scan calls yield for the pairs of a step. It leaves out some that it has had for a step before.
func (s *scanner) scan(at place, yield func(pair)) error {
	for _, m := range s.mutants[at] {
		yield(m)
	}
	return s.combinations(at, true, func(c combination) error {
		if _, ok := s.seen[c]; ok {
			return nil
		}
		s.seen[c] = struct{}{}
		return s.pairsOf(c, yield)
	})
}

// nearest returns the nearest step for each pair, and that for a step whose call can also lead to another state.
func (p *picker) nearest() (first map[pair]place, unclear *place, err error) {
	found := make([]map[pair]place, runtime.GOMAXPROCS(0))
	again := make([]*place, len(found))
	if err := p.eachState(func(w int) func(int) (bool, error) {
		s, first := p.scanner(), map[pair]place{}
		found[w] = first
		// last has the last state with each call, so that nothing has to be cleared.
		last := make([]int, len(p.g.Calls))
		return func(i int) (bool, error) {
			_, calls := p.g.Steps(p.order[i])
			for k, c := range calls {
				at := placeOf(i, k)
				if again[w] == nil && last[c] == i+1 {
					again[w] = &at
				}
				last[c] = i + 1
				if err := s.scan(at, func(q pair) {
					// This worker has no nearer one, since it goes on in the order of the places.
					if _, ok := first[q]; !ok {
						first[q] = at
					}
				}); err != nil {
					return false, err
				}
			}
			return true, nil
		}
	}); err != nil {
		return nil, nil, err
	}
	first = found[0]
	l := looks{stop: p.stop}
	for i, f := range found {
		if a := again[i]; a != nil && (unclear == nil || *a < *unclear) {
			unclear = a
		}
		if i == 0 {
			continue
		}
		found[i] = nil
		for q, at := range f {
			if err := l.look(); err != nil {
				return nil, nil, err
			}
			if old, ok := first[q]; !ok || at < old {
				first[q] = at
			}
		}
	}
	return first, unclear, nil
}

// cover has the pairs of some runs. A run is the shortest way to a step, and the step.
type cover struct {
	s *scanner
	// combinations counts the steps of the runs with each combination. A step on the way of several runs is only one. pairs counts the combinations with each pair, and the mutants. No count is 0.
	combinations map[combination]uint32
	pairs        map[pair]uint32
	// through has for each place in order how many steps of the runs start there.
	through []uint32
	// aloneOnly leaves out the pairs of two facts.
	aloneOnly bool
}

func (p *picker) cover(aloneOnly bool) *cover {
	return &cover{p.scanner(), map[combination]uint32{}, map[pair]uint32{}, make([]uint32, len(p.order)), aloneOnly}
}

// add adds a run, and reports whether it has a new pair.
func (c *cover) add(run place) (isNew bool, err error) { return c.change(run, true) }

// remove takes out a run that is there, and reports whether a pair is missing then.
func (c *cover) remove(run place) (missing bool, err error) { return c.change(run, false) }

func (c *cover) change(run place, more bool) (changed bool, err error) {
	before := len(c.pairs)
	if err := c.step(run, more); err != nil {
		return false, err
	}
	for i := run.state(); i != 0; i = c.s.by[i].state() {
		// The way to this state is there for the first step from it, and until the last one goes.
		if more {
			c.through[i]++
		}
		others := c.through[i] > 1
		if !more {
			c.through[i]--
		}
		if others {
			break
		}
		if err := c.step(c.s.by[i], more); err != nil {
			return false, err
		}
	}
	return len(c.pairs) != before, nil
}

func (c *cover) step(at place, more bool) error {
	pairs := func(q pair) {
		if !c.aloneOnly || q.alone() {
			tally(c.pairs, q, more)
		}
	}
	for _, m := range c.s.mutants[at] {
		pairs(m)
	}
	return c.s.combinations(at, false, func(q combination) error {
		if !tally(c.combinations, q, more) {
			return nil
		}
		return c.s.pairsOf(q, pairs)
	})
}

// tally adds 1 to the count of a key, or takes it away. It reports whether the key is new, or gone.
func tally[K comparable](in map[K]uint32, k K, more bool) bool {
	n := in[k]
	switch {
	case more:
		in[k] = n + 1
		return n == 0
	case n == 1:
		delete(in, k)
		return true
	}
	in[k] = n - 1
	return false
}

// drop takes out each run without which the others still have all pairs, from the last one on. It returns the rest, and how many steps they have.
func (c *cover) drop(runs []place) (kept []place, steps int, err error) {
	for _, run := range slices.Backward(runs) {
		missing, err := c.remove(run)
		if err != nil {
			return nil, 0, err
		}
		if !missing {
			continue
		}
		if _, err := c.add(run); err != nil {
			return nil, 0, err
		}
		kept = append(kept, run)
		steps += c.s.length(run)
	}
	slices.Reverse(kept)
	return kept, steps, nil
}

// length returns how many steps a run has.
func (p *picker) length(run place) int { return int(p.depth[run.state()]) + 1 }

// needed returns those of some runs that together have all their pairs, without one that adds nothing.
func (p *picker) needed(runs map[place]struct{}, aloneOnly bool) (kept []place, steps int, err error) {
	c, all := p.cover(aloneOnly), slices.Sorted(maps.Keys(runs))
	for _, run := range all {
		if _, err := c.add(run); err != nil {
			return nil, 0, err
		}
	}
	return c.drop(all)
}

// picked are the histories that a picker has chosen.
type picked struct {
	runs  []place
	steps int
	// lack is an error that the user has accepted with a limit, or nil.
	lack *stepsError
	// unclear is a step whose call can also lead to another state, or nil.
	unclear *place
}

// pick chooses the histories. limit is how many steps they can have, or 0 for the default. Without an own limit, it is an error if a pair does not fit.
func (p *picker) pick(limit int, key string) (*picked, error) {
	own := limit > 0
	if !own {
		limit = defaultMaxSteps
	}
	first, unclear, err := p.nearest()
	if err != nil {
		return nil, err
	}
	all, alone := map[place]struct{}{}, map[place]struct{}{}
	for q, at := range first {
		all[at] = struct{}{}
		if q.alone() {
			alone[at] = struct{}{}
		}
	}
	total := len(first)
	first = nil
	out := &picked{unclear: unclear}
	if out.runs, out.steps, err = p.needed(all, false); err != nil || out.steps <= limit {
		return out, err
	}
	lack := &stepsError{Limit: limit, Need: out.steps, Most: p.facts.most(), Key: key}

	// Each mutant and each fact alone must be there. After them, the runs for pairs come in an order in which near and far ones are mixed, and which is always the same.
	runs, steps, err := p.needed(alone, true)
	if err != nil {
		return nil, err
	}
	if steps > limit {
		lack.Few, lack.Need = true, steps
		return nil, lack
	}
	c := p.cover(false)
	for _, run := range runs {
		if _, err := c.add(run); err != nil {
			return nil, err
		}
		delete(all, run)
	}
	rest := slices.SortedFunc(maps.Keys(all), func(a, b place) int { return cmp.Or(cmp.Compare(mixed(a), mixed(b)), cmp.Compare(a, b)) })
	for more := true; more; {
		more = false
		// These are the runs that were too long. The others are there, or have nothing new.
		var long []place
		for _, run := range rest {
			if steps+p.length(run) > limit {
				long = append(long, run)
				continue
			}
			isNew, err := c.add(run)
			if err != nil {
				return nil, err
			}
			if isNew {
				runs, steps, more = append(runs, run), steps+p.length(run), true
			} else if _, err := c.remove(run); err != nil {
				return nil, err
			}
		}
		rest = long
		if more {
			// This can make room for more.
			slices.Sort(runs)
			if runs, steps, err = c.drop(runs); err != nil {
				return nil, err
			}
		}
	}
	if out.runs, out.steps = runs, steps; len(c.pairs) == total {
		return out, nil
	}
	lack.Part = percent(total-len(c.pairs), total)
	if !own {
		return nil, lack
	}
	out.lack = lack
	return out, nil
}

// mixed gives a place a number that says nothing about where it is.
func mixed(p place) uint64 {
	x := uint64(p)
	x = (x ^ x>>30) * 0xbf58476d1ce4e5b9
	x = (x ^ x>>27) * 0x94d049bb133111eb
	return x ^ x>>31
}

// run returns the states of a run, and the call that leads to each but the first.
func (p *picker) run(at place) run {
	n := p.length(at)
	r := run{states: make([]uint32, n+1), calls: make([]uint32, n)}
	for i := n; i > 0; i-- {
		next, calls := p.g.Steps(p.order[at.state()])
		r.states[i], r.calls[i-1] = next[at.step()], calls[at.step()]
		at = p.by[at.state()]
	}
	return r
}
