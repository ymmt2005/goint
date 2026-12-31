package datafile

import (
	"cmp"
	"container/heap"
	"math"
	"slices"
)

// combination is an action with the values of two parts of the state or of the data. All steps with it have the same pairs from these.
type combination struct {
	action uint32
	a, b   part
}

// queue has steps from a state, the one with the lowest cost first, and of several the first one. No cost ever gets lower, so the old one of a step says how low it can be at most. That saves looking at all steps each time.
type queue []costly

// costly is small, since there can be one for each step of the model.
type costly struct {
	cost int32
	step uint32
}

func newQueue(steps int) *queue {
	q := make(queue, steps)
	for k := range q {
		q[k] = costly{math.MinInt32, uint32(k)}
	}
	return &q
}

func (q queue) Len() int { return len(q) }
func (q queue) Less(i, j int) bool {
	return cmp.Or(cmp.Compare(q[i].cost, q[j].cost), cmp.Compare(q[i].step, q[j].step)) < 0
}
func (q queue) Swap(i, j int) { q[i], q[j] = q[j], q[i] }

// Push is only here for heap.Interface: nothing adds a step.
func (q *queue) Push(any) {}
func (q *queue) Pop() any { *q = (*q)[:len(*q)-1]; return nil }

// first returns the first step, if there is one. cost returns what a step costs now, or false if the step can go for good.
func (q *queue) first(cost func(step int) (int, bool, error)) (step int, ok bool, err error) {
	for len(*q) > 0 {
		top := &(*q)[0]
		n, ok, err := cost(int(top.step))
		now := int32(max(n, -math.MaxInt32))
		switch {
		case err != nil:
			return 0, false, err
		case !ok:
			heap.Pop(q)
		case now == top.cost:
			return int(top.step), true, nil
		default:
			top.cost = now
			heap.Fix(q, 0)
		}
	}
	return 0, false, nil
}

// cover has the pairs of some histories.
type cover struct {
	*picker
	looks
	// steps counts how often the histories have each step, and combinations the different steps with each combination. pairs counts the combinations with each pair, and the mutants. No count is 0.
	steps        map[place]uint32
	combinations map[combination]uint32
	pairs        map[pair]uint32
	// aloneOnly leaves out the pairs of two facts.
	aloneOnly bool
	// queues has for some states the steps from there that can have new pairs.
	queues map[int]*queue
	// shared counts the new pairs from the state before a step alone, for each action from the state last. All steps with the action have the same ones, until a step is added.
	shared map[uint32]int
	last   uint32
	// parts has the values of a step. The first ones are its own, and the others those of the state before it.
	parts []part
	own   int
}

func (p *picker) cover(aloneOnly bool) *cover {
	return &cover{picker: p, looks: looks{stop: p.stop}, steps: map[place]uint32{}, combinations: map[combination]uint32{}, pairs: map[pair]uint32{}, aloneOnly: aloneOnly, queues: map[int]*queue{}}
}

func (p *picker) coverOf(hs []history) (*cover, error) {
	c := p.cover(false)
	for _, h := range hs {
		if err := c.add(h); err != nil {
			return nil, err
		}
	}
	return c, nil
}

// add adds a history.
func (c *cover) add(h history) error {
	for _, at := range h {
		if err := c.step(at, true); err != nil {
			return err
		}
	}
	return nil
}

// remove takes out a history that is there, unless a pair is missing then. It reports whether the history is gone.
func (c *cover) remove(h history) (gone bool, err error) {
	before := len(c.pairs)
	// A history was added for its last steps, so these mostly show that it must stay.
	for i, at := range slices.Backward(h) {
		if err := c.step(at, false); err != nil {
			return false, err
		}
		if len(c.pairs) < before {
			return false, c.add(h[i:])
		}
	}
	return true, nil
}

// split sets the parts of a step, and returns its action.
func (c *cover) split(at place) (action uint32) {
	state := c.order[at.state()]
	next, calls := c.g.Steps(state)
	to, call := next[at.step()], calls[at.step()]
	vars := uint32(len(c.names))
	c.parts = append(c.parts[:0], part{2 * vars, call})
	for _, v := range c.after {
		_, n := c.g.Value(to, v)
		c.parts = append(c.parts, part{vars + uint32(v), n})
	}
	c.own = len(c.parts)
	for _, v := range c.before {
		_, n := c.g.Value(state, v)
		c.parts = append(c.parts, part{uint32(v), n})
	}
	return c.actions[call]
}

// each calls yield for the combinations of two parts, of which the first one is one of some.
func (c *cover) each(action uint32, from, to int, yield func(combination) error) error {
	for i := from; i < to; i++ {
		for _, b := range c.parts[i:] {
			if err := yield(combination{action, c.parts[i], b}); err != nil {
				return err
			}
		}
	}
	return c.look()
}

// pairsOf calls yield for the pairs of facts of a combination. No other combination of the step has them.
func (c *cover) pairsOf(q combination, yield func(pair)) error {
	return c.facts.pairs(&c.looks, q, func(p pair) {
		if !c.aloneOnly || p.alone() {
			yield(p)
		}
	})
}

// step adds a step, or takes it out.
func (c *cover) step(at place, more bool) error {
	if !tally(c.steps, at, more) {
		return c.look()
	}
	for _, m := range c.mutants[at] {
		tally(c.pairs, m, more)
	}
	if more {
		c.shared = nil
	}
	action := c.split(at)
	return c.each(action, 0, len(c.parts), func(q combination) error {
		if !tally(c.combinations, q, more) {
			return nil
		}
		return c.pairsOf(q, func(p pair) { tally(c.pairs, p, more) })
	})
}

// news returns how many pairs a step has that are not there yet.
func (c *cover) news(at place) (n int, err error) {
	if c.steps[at] > 0 {
		return 0, nil
	}
	count := func(p pair) {
		if c.pairs[p] == 0 {
			n++
		}
	}
	for _, m := range c.mutants[at] {
		count(m)
	}
	look := func(q combination) error {
		if c.combinations[q] > 0 {
			return nil
		}
		return c.pairsOf(q, count)
	}
	action := c.split(at)
	if err := c.each(action, 0, c.own, look); err != nil {
		return 0, err
	}
	if c.shared == nil || c.last != at.state() {
		c.shared, c.last = map[uint32]int{}, at.state()
	}
	shared, ok := c.shared[action]
	if !ok {
		before := n
		if err := c.each(action, c.own, len(c.parts), look); err != nil {
			return 0, err
		}
		shared, n = n-before, before
		c.shared[action] = shared
	}
	return n + shared, nil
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

// build adds a history for each of some steps that has a new pair, and lets it go on for up to so many steps while a next one has a new pair, too. All together can have so many steps. It returns the steps for which there was no room, also if they have nothing new.
func (c *cover) build(targets []place, room, goOn int) (hs []history, left []place, err error) {
	steps := 0
	for _, to := range targets {
		if steps+int(c.depth[to.state()])+1 > room {
			left = append(left, to)
			continue
		}
		n, err := c.news(to)
		if err != nil {
			return nil, nil, err
		}
		if n == 0 {
			continue
		}
		h := c.path(to)
		if err := c.add(h); err != nil {
			return nil, nil, err
		}
		for end := len(h) + min(goOn, room-steps-len(h)); len(h) < end; {
			at, ok, err := c.next(c.end(h[len(h)-1]))
			if err != nil {
				return nil, nil, err
			}
			if !ok {
				break
			}
			if err := c.step(at, true); err != nil {
				return nil, nil, err
			}
			h = append(h, at)
		}
		hs = append(hs, h)
		steps += len(h)
	}
	return hs, left, nil
}

// fill adds histories for each of some steps to those that are there, with build and drop, until all together have so many steps. It returns all histories, how many steps they have, and the steps for which there was no room.
func (c *cover) fill(hs []history, steps int, targets []place, limit, goOn int) (_ []history, _ int, left []place, err error) {
	for len(targets) > 0 {
		var more []history
		if more, targets, err = c.build(targets, limit-steps, goOn); err != nil {
			return nil, 0, nil, err
		}
		if len(more) == 0 {
			break
		}
		// This can make room for others.
		if hs, steps, err = c.drop(append(hs, more...)); err != nil {
			return nil, 0, nil, err
		}
	}
	for _, to := range targets {
		n, err := c.news(to)
		if err != nil {
			return nil, 0, nil, err
		}
		if n > 0 {
			left = append(left, to)
		}
	}
	return hs, steps, left, nil
}

// next returns the step from a state with the most new pairs, and the first one of several. It reports whether there is one.
func (c *cover) next(state int) (best place, ok bool, err error) {
	q := c.queues[state]
	if q == nil {
		q = newQueue(len(c.g.Next(c.order[state])))
		c.queues[state] = q
	}
	k, ok, err := q.first(func(k int) (cost int, ok bool, err error) {
		// A step never has more new pairs later, since drop leaves all pairs there.
		n, err := c.news(placeOf(state, k))
		return -n, n > 0, err
	})
	return placeOf(state, k), ok, err
}

// drop takes out each history without which the others still have all pairs, from the last one on. It returns the rest, and how many steps they have.
func (c *cover) drop(hs []history) (kept []history, steps int, err error) {
	for _, h := range slices.Backward(hs) {
		gone, err := c.remove(h)
		if err != nil {
			return nil, 0, err
		}
		if !gone {
			kept = append(kept, h)
			steps += len(h)
		}
	}
	slices.Reverse(kept)
	return kept, steps, nil
}
