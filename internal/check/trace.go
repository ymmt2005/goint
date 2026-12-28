package check

import (
	"context"
	"fmt"
	"slices"
	"sync"

	"github.com/ymmt2005/goint/internal/exec"
)

// The search does not note how it found a state, since this would need more memory than the
// states. All that it has is the level of each. That is enough to find the way to some states:
// one level after another, from the last one to the first, it runs the steps again, and keeps
// the states from which one of them can be reached in time. Then it goes forward from an
// initial state, and always takes the first step that leads to such a state.
//
// So a trace is the first one of the shortest ones, in the order in which the spec lists the
// steps. It does not depend on the workers. A trace takes up to about as long as the search, and more only if there are very
// many levels.
//
// After a limit, the search has not run all steps that lead to the last level. It may have run some branches in none of the
// states, it may have ended in the middle of a step that has no end in sight, and a step can lead to states and values that it
// does not have, see known. So for this level, goint repeats what the search did, in the same order, until it has one step to each
// end. Which one this is depends on the workers, as the states of this level do.

// end is where a trace ends: at the first one of some states that are all so many steps away.
type end struct {
	depth int
	// states are those of the last level. ways has those from which one of them can be reached, for each level.
	states *table
	ways   [][]*run
	// keys has those of the level that backward is at, in order.
	keys  []uint64
	trace *Trace
	// branch is the place of the branch that leads to the end if the search did not finish its level.
	branch int
	// then is nil, or gets the state at the end.
	then func(exec.State)
}

// trace returns the way to the first one of some states. The trace is empty until the search is over, and then can be nil.
func (s *search) trace(states *table, depth int, then func(exec.State)) *Trace {
	e := &end{depth: depth, states: states, ways: make([][]*run, depth+1), trace: &Trace{Vars: s.model.Vars}, then: then}
	s.ends = append(s.ends, e)
	return e.trace
}

// collector returns a function that adds the state of a worker to a table. The table is there when the first one comes.
func collector(t *table) (add func(w *worker), states func() *table) {
	var once sync.Once
	var found *table
	return func(w *worker) {
		once.Do(func() { found = t.like() })
		found.add(w.number, w.row)
	}, func() *table { return found }
}

// again returns the rows that a collector of a table has found, in the shape that the table has now.
func (s *search) again(t, found *table) []*run {
	rows, row := found.drain(), make([]uint32, len(s.vars))
	now := t.like()
	found.keysOf(rows, func(key []uint64, _ uint32) {
		found.shape.unpack(row, key)
		now.add(0, row)
	})
	return now.drain()
}

// findTraces completes all traces.
func (s *search) findTraces(ctx context.Context) error {
	if len(s.ends) == 0 {
		return ctx.Err()
	}
	depth := 0
	for _, e := range s.ends {
		depth = max(depth, e.depth)
		e.ways[e.depth] = s.again(s.states, e.states)
	}
	// Each time takes a pass over the whole table, so there must not be too many.
	b := &backward{s: s, levels: map[*table]*levels{}, most: max(levelsAtOnce, depth/16)}
	for ; depth > 0; depth-- {
		step := b.step
		if depth == s.unfinished {
			step = b.last
		}
		if err := step(ctx, depth); err != nil {
			return err
		}
	}
	start, known := &state{}, map[taken]*state{}
	for _, e := range s.ends {
		at := start
		for depth, ways := range e.ways {
			only := -1
			if depth > 0 && depth == s.unfinished {
				// The search may not have come to the other branches, or not to their end.
				only = e.branch
			}
			if at = s.next(at, depth, ways, only, known); at == nil {
				return ctx.Err()
			}
			e.trace.States = append(e.trace.States, at.values)
			e.trace.Steps = append(e.trace.Steps, at.events)
		}
		if e.then != nil {
			e.then(at.values)
		}
	}
	return s.stopped(ctx)
}

// known sets the next row of a worker to the numbers of a state after another one. It returns false if the search has certainly not found it, since it
// lacks a value. The value gets no number: there can be more of them than the limit allows.
func (s *search) known(w *worker, st, before exec.State, beforeRow []uint32) bool {
	// After StoreLimit, there can be numbers that no state has, because another variable had none left.
	return s.vars.find(w.next, st, before, beforeRow) && s.states.shape.fits(w.next)
}

// taken is a step of a trace: to the state with a key.
type taken struct {
	from *state
	to   string
}

// state is one of a trace.
type state struct {
	values exec.State
	row    []uint32
	events []exec.Event
}

// next returns the first state after another one that is one of some states. It is nil if the context has ended. If only is
// not negative, it is the only branch to try. depth is the level of these states. Traces often begin with the same steps, which are in known.
func (s *search) next(from *state, depth int, ways []*run, only int, known map[taken]*state) *state {
	w := s.workers[0]
	condition, branches := Step, s.step
	if from.values == nil {
		condition, branches = Init, s.init
	}
	key := make([]uint64, s.states.shape.words)
	// All branches of a group ran on the same values, so one look is enough for them.
	old := map[*group]bool{}
	for i, b := range branches {
		if only >= 0 && i != only {
			continue
		}
		if condition == Step {
			g := s.groupOf[i]
			ran, ok := old[g]
			if !ok {
				ran = s.ranBefore(g, from.row, depth-1)
				old[g] = ran
			}
			if ran {
				continue
			}
			w.ran[i]++
		}
		var to *state
		// A mistake before the state is impossible, or the search would have run into it.
		_ = w.Next(b, from.values, func(next exec.State) {
			if !s.known(w, next, from.values, from.row) {
				return
			}
			if s.states.shape.pack(key, w.next); w.a.has(s.states.shape, ways, key) {
				to = &state{values: slices.Clone(next), row: slices.Clone(w.next)}
				// The rest of the step can be very long, if a limit ended it.
				panic(exec.ErrFound)
			}
		})
		if s.stop.Load() {
			return nil
		}
		if to == nil {
			continue
		}
		step := taken{from, fmt.Sprint(key)}
		if k := known[step]; k != nil {
			return k
		}
		to.events = s.explainTo(condition, i, from.values, to.values)
		known[step] = to
		return to
	}
	panic("goint: no step leads to a state again")
}

// ranBefore reports whether a group ran on the values of a row in a level before this one. So it leads only to states that were found earlier, and
// it can take long to see this again.
func (s *search) ranBefore(g *group, row []uint32, level int) bool {
	if g.ran == nil {
		return false
	}
	s.looks++
	key := make([]uint64, g.ran.shape.words)
	g.ran.shape.pack(key, row)
	tag, ok := s.workers[0].a.tag(g.ran.shape, slices.Concat(g.ran.runs, g.ran.fresh), key)
	return ok && int(tag) < level
}

// backward finds the states that lead to an end.
type backward struct {
	s *search
	// levels has the rows of tables by level, for several of them at once.
	levels map[*table]*levels
	// most is how many levels are there at once.
	most int
}

// leading has the values with which the branches of a group lead to an end.
type leading struct {
	table *table
	keys  []uint64
}

type levels struct {
	from int
	rows [][]*sorted
}

// levelsAtOnce is how many levels are there at once, if there are not very many. Only tests change it.
var levelsAtOnce = 64

func (b *backward) level(t *table, depth int) *cursor {
	l := b.levels[t]
	if l == nil || depth < l.from {
		from := max(0, depth-b.most+1)
		l = &levels{from, t.levels(uint32(from), uint32(depth))}
		b.levels[t] = l
	}
	return b.s.cursorOfPieces(l.rows[depth-l.from])
}

// open returns the ends in a level or behind it.
func (b *backward) open(depth int) (ends []*end) {
	for _, e := range b.s.ends {
		if e.depth >= depth {
			ends = append(ends, e)
			e.keys = b.s.states.sortedKeys(e.ways[depth])
		}
	}
	return ends
}

// close ends a step to the level before.
func (b *backward) close(ctx context.Context, depth int, ends []*end, before []*table) error {
	for i, e := range ends {
		e.keys, e.ways[depth-1] = nil, before[i].drain()
	}
	return b.s.stopped(ctx)
}

// leads runs some branches on the state of a worker, and calls found once for each end that they lead to, with the first branch that does.
func (b *backward) leads(w *worker, branches []int, ends []*end, found func(end, branch int)) {
	s, shape, open := b.s, b.s.states.shape, len(ends)
	w.found = append(w.found[:0], make([]bool, len(ends))...)
	for _, j := range branches {
		if open == 0 {
			return
		}
		w.ran[j]++
		// See next about mistakes.
		_ = w.Next(s.step[j], w.state, func(next exec.State) {
			if !s.known(w, next, w.state, w.row) {
				return
			}
			w.key = append(w.key[:0], make([]uint64, shape.words)...)
			shape.pack(w.key, w.next)
			for i, e := range ends {
				if !w.found[i] && hasKey(e.keys, w.key) {
					w.found[i] = true
					open--
					found(i, j)
				}
			}
			if open == 0 {
				panic(exec.ErrFound)
			}
		})
	}
}

// last goes from the last level of an unfinished search to the one before it, and finds one way to each end. It does what the search did, in the same
// order, and stops when it has them all. So it takes no longer than the search, which may have ended in the middle of a step with no end in sight.
func (b *backward) last(ctx context.Context, depth int) error {
	s := b.s
	ends := b.open(depth)
	before := make([]*table, len(ends))
	for i, g := range s.groups[:s.at.group+1] {
		var open []int
		var keys []*end
		for end := range ends {
			if before[end] == nil {
				open, keys = append(open, end), append(keys, ends[end])
			}
		}
		if len(open) == 0 {
			break
		}
		t := g.table(s)
		rows := b.level(t, depth-1)
		if i == s.at.group {
			rows = s.cursor(s.at.rows)
		}
		// from has the row that leads to each of them.
		from := make([]*table, len(open))
		for k := range from {
			from[k] = t.like()
		}
		if err := b.once(ctx, t, rows, len(open), func(w *worker, first func(int) bool) {
			b.leads(w, g.branches, keys, func(k, branch int) {
				if first(k) {
					keys[k].branch = branch
					from[k].add(w.number, w.row)
				}
			})
		}); err != nil {
			return err
		}
		n := 0
		wanted := make([][]uint64, len(open))
		for k, end := range open {
			if wanted[k] = t.sortedKeys(from[k].drain()); len(wanted[k]) > 0 {
				before[end] = s.states.like()
				n++
			}
		}
		if n == 0 {
			continue
		}
		// Any state with the same values does.
		if err := b.once(ctx, s.states, b.level(s.states, depth-1), n, func(w *worker, first func(int) bool) {
			w.key = append(w.key[:0], make([]uint64, t.shape.words)...)
			t.shape.pack(w.key, w.row)
			for k, end := range open {
				if hasKey(wanted[k], w.key) && first(k) {
					before[end].add(w.number, w.row)
				}
			}
		}); err != nil {
			return err
		}
	}
	return b.close(ctx, depth, ends, before)
}

// once calls f for the rows of a table until it has found n things. For each, first returns true only once.
func (b *backward) once(ctx context.Context, t *table, c *cursor, n int, f func(w *worker, first func(int) bool)) error {
	s := b.s
	var mu sync.Mutex
	found := map[int]bool{}
	first := func(k int) bool {
		mu.Lock()
		defer mu.Unlock()
		if found[k] {
			return false
		}
		if found[k] = true; len(found) == n {
			// This also ends the steps that others are in.
			s.stop.Store(true)
		}
		return true
	}
	err := s.each(ctx, t, c, nil, func(w *worker) error { f(w, first); return nil })
	s.stop.Store(false)
	if ctx.Err() != nil {
		// The context may have set stop just before.
		return ctx.Err()
	}
	return err
}

// step goes from a level to the one before it.
func (b *backward) step(ctx context.Context, depth int) error {
	s := b.s
	ends := b.open(depth)
	before := make([]*table, len(ends))
	for i := range before {
		before[i] = s.states.like()
	}
	from := make([][]leading, len(s.groups))
	for i, g := range s.groups {
		if g.ran == nil {
			continue
		}
		for range ends {
			from[i] = append(from[i], leading{table: g.ran.like()})
		}
		if err := s.each(ctx, g.ran, b.level(g.ran, depth-1), nil, func(w *worker) error {
			b.leads(w, g.branches, ends, func(end, _ int) { from[i][end].table.add(w.number, w.row) })
			return nil
		}); err != nil {
			return err
		}
		for end := range from[i] {
			f := &from[i][end]
			f.keys = f.table.sortedKeys(f.table.drain())
		}
	}
	if err := s.each(ctx, s.states, b.level(s.states, depth-1), nil, func(w *worker) error {
		for i, g := range s.groups {
			if g.ran == nil {
				b.leads(w, g.branches, ends, func(end, _ int) { before[end].add(w.number, w.row) })
				continue
			}
			w.key = append(w.key[:0], make([]uint64, g.ran.shape.words)...)
			g.ran.shape.pack(w.key, w.row)
			for end, f := range from[i] {
				if hasKey(f.keys, w.key) {
					before[end].add(w.number, w.row)
				}
			}
		}
		return nil
	}); err != nil {
		return err
	}
	return b.close(ctx, depth, ends, before)
}
