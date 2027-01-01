package datafile

import (
	"cmp"
	"maps"
	"math"
	"math/bits"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/exec"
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

// history has the steps of a history, from the initial state on.
type history []place

// picker chooses histories that have each pair of facts with each action, wherever the graph has such a step.
//
// First, it finds the targets: the nearest step for each pair. That is a minimum, so the workers can look for it in any order, and the result depends only on the graph. Then, it makes histories that lead to targets and go on
// from there, until they have all pairs. Many targets need no history of their own, since another one has their pairs on its way.
type picker struct {
	stop  func() error
	g     *check.Graph
	names []string
	facts *facts
	// large is how many facts a big value has at least. A smaller one fits into a few words of a bitset, so looking at it again costs less than remembering it. A big one can be the same in most states, and then looking at it in each would take most of the time.
	large int
	// actions has a number for the action of each call, and data one for all that a test gives the code.
	actions, data []uint32
	// step is the name of a step without an action.
	step string
	// before and after are the variables with facts about the state before and after a step.
	before, after []int
	// order has the states as a breadth-first search finds them, and depth how many steps lead to each of them.
	order, depth []uint32
	// into has the last steps of all shortest ways to the states, one state after another, and intoEnd where those of each state end.
	into    []place
	intoEnd []uint64
	// index has the place in order for each state.
	index []uint32
	// mutants has a pair for each mutant that the step at a place is the nearest one to notice.
	mutants map[place][]pair
}

func newPicker(stop func() error, g *check.Graph, names []string, step string) (*picker, error) {
	p := &picker{step: step, stop: stop, g: g, names: names, large: 64, mutants: map[place][]pair{}}
	p.before, p.after = sides(g.Reads)
	for i, c := range g.Calls {
		// Calls are sorted by their actions, and then by their data.
		n, d := uint32(0), uint32(0)
		if i > 0 {
			n = p.actions[i-1]
			if g.Calls[i-1].Action != c.Action {
				n++
			}
			d = p.data[i-1]
			if g.Calls[i-1].CompareData(c) != 0 {
				d++
			}
		}
		p.actions, p.data = append(p.actions, n), append(p.data, d)
	}
	var err error
	if p.facts, err = newFacts(stop, g, names, p.before, p.after); err != nil {
		return nil, err
	}
	n := g.Len()
	p.order, p.depth, p.index = make([]uint32, 1, n), make([]uint32, 1, n), make([]uint32, n)
	seen := make([]bool, n)
	seen[0] = true
	l := looks{stop: stop}
	for i := 0; i < len(p.order); i++ {
		for _, to := range g.Next(p.order[i]) {
			if err := l.look(); err != nil {
				return nil, err
			}
			if !seen[to] {
				seen[to] = true
				p.index[to] = uint32(len(p.order))
				p.order, p.depth = append(p.order, to), append(p.depth, p.depth[i]+1)
			}
		}
	}
	// One pass counts the steps into each state, and the next one writes them.
	p.intoEnd = make([]uint64, n+1)
	each := func(yield func(to uint32, at place)) error {
		for i, state := range p.order {
			for k, to := range g.Next(state) {
				if err := l.look(); err != nil {
					return err
				}
				if to := p.index[to]; p.depth[to] == p.depth[i]+1 {
					yield(to, placeOf(i, k))
				}
			}
		}
		return nil
	}
	if err := each(func(to uint32, _ place) { p.intoEnd[to+1]++ }); err != nil {
		return nil, err
	}
	for i := range n {
		p.intoEnd[i+1] += p.intoEnd[i]
	}
	p.into = make([]place, p.intoEnd[n])
	// Now each entry is where the steps into the state begin, and moves to where they end.
	if err := each(func(to uint32, at place) {
		p.into[p.intoEnd[to]] = at
		p.intoEnd[to]++
	}); err != nil {
		return nil, err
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

// eachState calls the functions that begin returns for the places of all states in order. Each worker gets its states in ascending order. The function returns false to end its worker.
func (p *picker) eachState(workers int, begin func(worker int) func(state int) (bool, error)) error {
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

// bitset is a set of facts: words has the places in bits that are not 0.
type bitset struct {
	bits  []uint64
	words []uint32
}

// scanner finds the pairs of the steps from a state that it has not found yet.
type scanner struct {
	*picker
	looks
	// had has the pairs that it has found, for each action. A key is a fact x and the place of 64 facts y in bits, and the value has a bit for each y. Most steps have no new pair, and one look says so for many of them.
	had []map[uint64]uint64
	// all has the facts of the step, and one those of a single value.
	all, one bitset
	// shared has the facts of the state before the step, which all steps from there have, and own the others. done has the actions of the steps so far.
	shared, own, done []uint32
	// big has the values of the step with many facts, and small the others. Big ones have many words even as bits, so crossed has the combinations with them, and goint looks at each only once.
	big, small []part
	crossed    map[combination]struct{}
}

func (p *picker) scanner() *scanner {
	words := len(p.facts.numbers)/64 + 1
	return &scanner{picker: p, looks: looks{stop: p.stop}, had: make([]map[uint64]uint64, p.actions[len(p.actions)-1]+1), all: bitset{bits: make([]uint64, words)}, one: bitset{bits: make([]uint64, words)}, crossed: map[combination]struct{}{}}
}

// scan calls yield for each new pair of the steps from a state, with the number of the step. The state is a place in order.
func (s *scanner) scan(i int, yield func(step int, q pair)) error {
	state := s.order[i]
	next, calls := s.g.Steps(state)
	if len(calls) == 0 {
		return s.look()
	}
	vars := uint32(len(s.names))
	s.shared, s.all.words, s.done, s.big, s.small = s.shared[:0], s.all.words[:0], s.done[:0], s.big[:0], s.small[:0]
	for _, v := range s.before {
		_, n := s.g.Value(state, v)
		s.shared = s.take(s.shared, part{uint32(v), n})
	}
	big, small := len(s.big), len(s.small)
	s.all.set(s.shared)
	for k, c := range calls {
		action := s.actions[c]
		s.big, s.small = s.big[:big], s.small[:small]
		s.own = s.take(s.own[:0], part{2 * vars, c})
		for _, v := range s.after {
			_, n := s.g.Value(next[k], v)
			s.own = s.take(s.own, part{vars + uint32(v), n})
		}
		if err := s.cross(action, k, yield); err != nil {
			return err
		}
		words := len(s.all.words)
		s.all.set(s.own)
		// The numbers of these facts are below those of the state before, so this finds all pairs with one of them.
		if err := s.pairs(&s.all, action, s.own, k, yield); err != nil {
			return err
		}
		s.all.clear(s.own)
		s.all.words = s.all.words[:words]
		// The pairs of facts about the state before are the same for each step with this action.
		if !slices.Contains(s.done, action) {
			s.done = append(s.done, action)
			if err := s.pairs(&s.all, action, s.shared, k, yield); err != nil {
				return err
			}
		}
	}
	s.all.clear(s.shared)
	return s.look()
}

// take adds the facts of a value to others, unless they are many.
func (s *scanner) take(facts []uint32, a part) []uint32 {
	list := s.facts.list(a)
	if len(list) >= s.large {
		s.big = append(s.big, a)
		return facts
	}
	s.small = append(s.small, a)
	return append(facts, list...)
}

// cross calls yield for each new pair of a step with a fact of a big value.
func (s *scanner) cross(action uint32, step int, yield func(int, pair)) error {
	for i, a := range s.big {
		for _, others := range [][]part{s.big[i:], s.small} {
			for _, b := range others {
				q := combination{action, a, b}
				if _, ok := s.crossed[q]; ok {
					continue
				}
				s.crossed[q] = struct{}{}
				// The smaller fact of a pair can be in any of the two.
				for _, q := range [][2]part{{a, b}, {b, a}} {
					others := s.facts.list(q[1])
					s.one.set(others)
					if err := s.pairs(&s.one, action, s.facts.list(q[0]), step, yield); err != nil {
						return err
					}
					s.one.clear(others)
					s.one.words = s.one.words[:0]
				}
			}
		}
	}
	return nil
}

func (s *scanner) hadOf(action uint32) map[uint64]uint64 {
	if s.had[action] == nil {
		s.had[action] = map[uint64]uint64{}
	}
	return s.had[action]
}

func (s *bitset) set(facts []uint32) {
	for _, f := range facts {
		if s.bits[f/64] == 0 {
			s.words = append(s.words, f/64)
		}
		s.bits[f/64] |= 1 << (f % 64)
	}
}

func (s *bitset) clear(facts []uint32) {
	for _, f := range facts {
		s.bits[f/64] &^= 1 << (f % 64)
	}
}

// pairs calls yield for each new pair of one of some facts with a fact of the step that does not have a smaller number.
func (s *scanner) pairs(in *bitset, action uint32, facts []uint32, step int, yield func(int, pair)) error {
	had := s.hadOf(action)
	for _, x := range facts {
		for _, w := range in.words {
			// A single value can have many facts, so this counts all words.
			if err := s.look(); err != nil {
				return err
			}
			b := in.bits[w]
			if w < x/64 {
				continue
			} else if w == x/64 {
				b &= ^uint64(0) << (x % 64)
			}
			key := uint64(x)<<32 | uint64(w)
			old := had[key]
			if b &^= old; b == 0 {
				continue
			}
			had[key] = old | b
			for ; b != 0; b &= b - 1 {
				yield(step, pair{action, x, w*64 + uint32(bits.TrailingZeros64(b))})
			}
		}
	}
	return nil
}

// nearest returns the nearest step for each pair, and that for a step whose call can also lead to another state or answer.
func (p *picker) nearest() (first map[pair]place, unclear *place, err error) {
	type found struct {
		pair
		at place
	}
	// In blocks, since a slice that grows needs its memory twice, and this can be most of what goint has.
	const block = 1 << 14
	// The number of cores can change at any time.
	workers := runtime.GOMAXPROCS(0)
	founds, again := make([][][]found, workers), make([]*place, workers)
	if err := p.eachState(workers, func(w int) func(int) (bool, error) {
		s := p.scanner()
		// last has the last state with the data of each call, so that nothing has to be cleared.
		last := make([]int, len(p.g.Calls))
		return func(i int) (bool, error) {
			_, calls := p.g.Steps(p.order[i])
			for k, c := range calls {
				d := p.data[c]
				if again[w] == nil && last[d] == i+1 {
					at := placeOf(i, k)
					again[w] = &at
				}
				last[d] = i + 1
			}
			// This worker has no nearer step for a pair, since it goes on in the order of the places.
			return true, s.scan(i, func(step int, q pair) {
				last := len(founds[w]) - 1
				if last < 0 || len(founds[w][last]) == block {
					founds[w] = append(founds[w], make([]found, 0, block))
					last++
				}
				founds[w][last] = append(founds[w][last], found{q, placeOf(i, step)})
			})
		}
	}); err != nil {
		return nil, nil, err
	}
	first = map[pair]place{}
	for at, mutants := range p.mutants {
		for _, m := range mutants {
			first[m] = at
		}
	}
	l := looks{stop: p.stop}
	for _, a := range again {
		if a != nil && (unclear == nil || *a < *unclear) {
			unclear = a
		}
	}
	for _, blocks := range founds {
		for i, fs := range blocks {
			blocks[i] = nil
			for _, f := range fs {
				if err := l.look(); err != nil {
					return nil, nil, err
				}
				if old, ok := first[f.pair]; !ok || f.at < old {
					first[f.pair] = f.at
				}
			}
		}
	}
	return first, unclear, nil
}

// end returns the place of the state that a step leads to.
func (p *picker) end(at place) int { return int(p.index[p.g.Next(p.order[at.state()])[at.step()]]) }

// path returns a shortest way to a step, and the step. There can be several ways. The choice says nothing about them and is always the same for a step, so that histories with the same steps in the end come there on different ways.
func (p *picker) path(to place) history {
	n := int(p.depth[to.state()])
	random := exec.NewRandom(uint64(to))
	h := make(history, n+1)
	h[n] = to
	for i := n; i > 0; i-- {
		state := h[i].state()
		ways := p.into[p.intoEnd[state-1]:p.intoEnd[state]]
		h[i-1] = ways[random.Next()%uint64(len(ways))]
	}
	return h
}

// addExtra adds steps after the last one with something new, as far as there is room for them: the code can break something inside in a step, and only a later one shows it. Each history gets two steps that change a variable that some step reads,
// and then one that changes only others. Such a variable is only for the test, for example with an answer of the code. Most steps that change nothing else are refusals, which seldom show what is broken.
//
// Each time, it takes the call that the histories have the least.
func (p *picker) addExtra(hs []history, room int) (steps int, err error) {
	used := make([]int, len(p.g.Calls))
	l := looks{stop: p.stop}
	for _, h := range hs {
		for _, at := range h {
			if err := l.look(); err != nil {
				return 0, err
			}
			used[p.call(at)]++
		}
	}
	type kind struct {
		state uint32
		read  bool
	}
	queues := map[kind]*queue{}
	for i, h := range hs {
		state := p.order[p.end(h[len(h)-1])]
		for _, read := range []bool{true, true, false} {
			if steps == room {
				return steps, nil
			}
			next, calls := p.g.Steps(state)
			q := queues[kind{state, read}]
			if q == nil {
				q = newQueue(len(next))
				queues[kind{state, read}] = q
			}
			best, ok, err := q.first(func(k int) (int, bool, error) {
				return used[calls[k]], next[k] != state && p.changesRead(state, next[k]) == read, l.look()
			})
			if err != nil {
				return 0, err
			}
			if !ok {
				continue
			}
			used[calls[best]]++
			hs[i] = append(hs[i], placeOf(int(p.index[state]), best))
			state = next[best]
			steps++
		}
	}
	return steps, nil
}

// call returns the number of the call of a step.
func (p *picker) call(at place) uint32 {
	_, calls := p.g.Steps(p.order[at.state()])
	return calls[at.step()]
}

// changesRead reports whether two states differ in a variable that some step reads.
func (p *picker) changesRead(a, b uint32) bool {
	return slices.ContainsFunc(p.before, func(v int) bool {
		_, x := p.g.Value(a, v)
		_, y := p.g.Value(b, v)
		return x != y
	})
}

// picked are the histories that a picker has chosen.
type picked struct {
	histories []history
	steps     int
	// lack says which pairs are missing, or is nil.
	lack *stepsError
	// unclear is a step whose call can also lead to another state or answer, or nil.
	unclear *place
}

// pick chooses the histories. limit is how many steps they can have, or 0 for the default.
func (p *picker) pick(limit int, key string) (*picked, error) {
	limit = cmp.Or(limit, defaultMaxSteps)
	first, unclear, err := p.nearest()
	if err != nil {
		return nil, err
	}
	// So the pairs need no memory while goint chooses.
	all := len(first)
	out := &picked{unclear: unclear}
	if out.histories, out.steps, out.lack, err = p.fit(first, limit, key); err != nil {
		return nil, err
	}
	more, err := p.addExtra(out.histories, limit-out.steps)
	if err != nil {
		return nil, err
	}
	out.steps += more
	if out.lack != nil {
		// The extra steps can have some of the missing pairs.
		c, err := p.coverOf(out.histories)
		if err != nil {
			return nil, err
		}
		if out.lack.Missing = all - len(c.pairs); out.lack.Missing == 0 {
			out.lack = nil
		}
	}
	// The first history that fails is a short one then.
	slices.SortStableFunc(out.histories, func(a, b history) int { return cmp.Compare(len(a), len(b)) })
	return out, nil
}

// choose returns histories with all pairs of some steps, or only with those of a fact alone. It begins with the nearest step, and once more with the farthest one, and takes what has fewer steps. ok is false if goint gave up both times.
func (p *picker) choose(targets []place, aloneOnly bool, limit int) (best []history, least int, ok bool, err error) {
	far := slices.Clone(targets)
	slices.Reverse(far)
	for _, targets := range [][]place{targets, far} {
		c := p.cover(aloneOnly)
		hs, steps, left, err := c.fill(nil, 0, targets, enough(limit), math.MaxInt)
		if err != nil {
			return nil, 0, false, err
		}
		if len(left) == 0 && (!ok || steps < least) {
			best, least, ok = hs, steps, true
		}
	}
	return best, least, ok, nil
}

// fit returns histories with all pairs. If they do not fit into the limit, it returns others with as many as fit, and the error without Missing. If not even the mutants and the facts alone fit, that is the error.
func (p *picker) fit(first map[pair]place, limit int, key string) (hs []history, steps int, lack *stepsError, err error) {
	all, alone := map[place]struct{}{}, map[place]struct{}{}
	l, pairs := looks{stop: p.stop}, 0
	for q, at := range first {
		if err := l.look(); err != nil {
			return nil, 0, nil, err
		}
		all[at] = struct{}{}
		if q.alone() {
			alone[at] = struct{}{}
		} else if q.x != always {
			// With always, it is the other fact alone, once more.
			pairs++
		}
	}
	targets := slices.Sorted(maps.Keys(all))
	lack = &stepsError{Limit: limit, Pairs: pairs, Key: key, Most: p.facts.most()}
	hs, steps, ok, err := p.choose(targets, false, limit)
	if err != nil || ok && steps <= limit {
		return hs, steps, nil, err
	}
	lack.Need = steps

	// Each mutant and each fact alone must be there. After them, the steps for pairs come in an order in which near and far ones are mixed, and which is always the same.
	hs, steps, ok, err = p.choose(slices.Sorted(maps.Keys(alone)), true, limit)
	switch {
	case err != nil:
		return nil, 0, nil, err
	case !ok:
		lack.Few = true
		return nil, 0, nil, lack
	case steps > limit:
		// A choice with more can have fewer steps.
		if lack.Few = true; lack.Need == 0 || steps < lack.Need {
			lack.Need = steps
		}
		return nil, 0, nil, lack
	}
	mixed := func(at place) uint64 { return exec.NewRandom(uint64(at)).Next() }
	slices.SortFunc(targets, func(a, b place) int { return cmp.Compare(mixed(a), mixed(b)) })
	// Without an end, one history could have all the room, and the pairs would come from a single part of the model.
	const longest = 100
	c, err := p.coverOf(hs)
	if err != nil {
		return nil, 0, nil, err
	}
	hs, steps, _, err = c.fill(hs, steps, targets, limit, longest)
	return hs, steps, lack, err
}

// run returns the states of a history, and the call that leads to each but the first.
func (p *picker) run(h history) run {
	r := run{states: []uint32{p.order[0]}}
	for _, at := range h {
		r.states, r.calls = append(r.states, p.order[p.end(at)]), append(r.calls, p.call(at))
	}
	return r
}
