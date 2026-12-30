package check

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"slices"
	"sync"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/value"
)

// This file decides temporal properties, after the search has found all states. It evaluates the parts of a property in all states and for all steps, and gives the answers to package temporal, which knows
// nothing of Quint.

// property is a temporal property with all quantifiers written out.
type property struct {
	condition int
	formula   *temporal.Formula
	holds     []instance[*core.Holds]
	steps     []instance[*core.Step]
	fair      []instance[*core.Fair]
	// conditions is how many numbers the instances have.
	conditions int
	// fairness are the formulas for the fair actions.
	fairness map[*temporal.Formula]bool
}

// instance is a part of a formula, and the elements that the quantifiers around it chose.
type instance[T core.Formula] struct {
	part   T
	locals []value.Value
	// number is that of its condition. A fair action has two: whether it can be taken, and after it, whether a step takes it.
	number int
}

const (
	// maxElements is how many elements a quantifier around a temporal formula can have, and maxParts how many conditions and elements there can be in all. docs/temporal.md has all limits.
	maxElements = 1000
	maxParts    = 10000
)

// expand writes out the quantifiers of a property.
func expand(w *exec.Worker, condition int, f core.Formula) (*property, error) {
	p := &property{condition: condition, fairness: map[*temporal.Formula]bool{}}
	parts := 0
	count := func() error {
		if parts++; parts > maxParts {
			return fmt.Errorf("%w: with all quantifiers written out, it has more than %d parts", temporal.ErrTooLarge, maxParts)
		}
		return nil
	}
	next := func() *temporal.Formula {
		p.conditions++
		return temporal.Cond(p.conditions - 1)
	}
	var write func(f core.Formula, locals []value.Value, done map[core.Formula]*temporal.Formula) (*temporal.Formula, error)
	write = func(f core.Formula, locals []value.Value, done map[core.Formula]*temporal.Formula) (out *temporal.Formula, err error) {
		if out := done[f]; out != nil {
			// A part can occur twice, as in an iff.
			return out, nil
		}
		one := func(f core.Formula, op func(*temporal.Formula) *temporal.Formula) (*temporal.Formula, error) {
			of, err := write(f, locals, done)
			return op(of), err
		}
		switch f := f.(type) {
		case *core.Holds:
			out, err = next(), count()
			p.holds = append(p.holds, instance[*core.Holds]{f, locals, out.Cond})
		case *core.Step:
			out, err = next(), count()
			p.steps = append(p.steps, instance[*core.Step]{f, locals, out.Cond})
		case *core.Fair:
			can, takes := next(), next()
			p.fair = append(p.fair, instance[*core.Fair]{f, locals, can.Cond})
			if out, err = temporal.WeakFair(can, takes), count(); f.Strong {
				out = temporal.StrongFair(can, takes)
			}
			p.fairness[out] = true
		case *core.Not:
			out, err = one(f.Of, temporal.Not)
		case *core.Always:
			out, err = one(f.Of, temporal.Always)
		case *core.Eventually:
			out, err = one(f.Of, temporal.Eventually)
		case *core.Join:
			parts := make([]*temporal.Formula, len(f.Parts))
			for i, part := range f.Parts {
				if parts[i], err = write(part, locals, done); err != nil {
					return nil, err
				}
			}
			if out = temporal.And(parts...); f.Or {
				out = temporal.Or(parts...)
			}
		case *core.Each:
			elements, err := w.Elements(f.Of, locals, maxElements)
			if err != nil {
				return nil, err
			}
			var parts []*temporal.Formula
			for _, e := range elements {
				if err := count(); err != nil {
					return nil, err
				}
				part, err := write(f.In, append(slices.Clip(locals), e), map[core.Formula]*temporal.Formula{})
				if err != nil {
					return nil, err
				}
				parts = append(parts, part)
			}
			if out = temporal.And(parts...); f.Some {
				out = temporal.Or(parts...)
			}
		default:
			panic("goint: unknown formula")
		}
		done[f] = out
		return out, err
	}
	var err error
	if p.formula, err = write(f, nil, map[core.Formula]*temporal.Formula{}); err != nil {
		return nil, err
	}
	return p, nil
}

// assumed returns the fairness that a property assumes: what is on the left side of an implies, which is an or with a not by now. There can be several of these properties
// in an and. Fairness does not depend on the place in a behavior, so it does not matter whether there is an always or eventually in between.
func (p *property) assumed() (all [][]*temporal.Formula) {
	var visit func(f *temporal.Formula, around []*temporal.Formula)
	visit = func(f *temporal.Formula, around []*temporal.Formula) {
		switch f.Op {
		case temporal.OpAnd:
			for _, a := range f.Args {
				visit(a, around)
			}
		case temporal.OpAlways, temporal.OpEventually:
			visit(f.Args[0], around)
		case temporal.OpOr:
			fair := slices.Clip(around)
			var left func(f *temporal.Formula)
			left = func(f *temporal.Formula) {
				if p.fairness[f] {
					fair = append(fair, f)
				} else if f.Op == temporal.OpAnd {
					for _, a := range f.Args {
						left(a)
					}
				}
			}
			for _, a := range f.Args {
				if a.Op == temporal.OpNot {
					left(a.Args[0])
				}
			}
			if len(fair) > len(around) && !slices.ContainsFunc(all, func(o []*temporal.Formula) bool { return slices.Equal(o, fair) }) {
				all = append(all, fair)
			}
			for _, a := range f.Args {
				if !p.fairness[a] {
					visit(a, fair)
				}
			}
		}
	}
	visit(p.formula, nil)
	return all
}

// observer evaluates the conditions of a property. Each goroutine has its own.
type observer struct {
	*exec.Worker
	s *search
	g *Graph
	p *property

	state exec.State
	row   []uint32
	// rows and states have the states after it.
	rows   [][]uint32
	states []exec.State
	// stay has the conditions of the step that stays, and steps those of the others.
	stay  temporal.Set
	steps []temporal.Set
	// way is a state to which a fair action leads, and key is for it. places has the places of the states after the current one, if there are many.
	way    []uint32
	key    []uint64
	places map[uint32]int
}

func (s *search) observer(w *exec.Worker, g *Graph, p *property) *observer {
	vars := len(s.vars)
	return &observer{
		Worker: w, s: s, g: g, p: p, state: make(exec.State, vars), row: make([]uint32, vars), stay: temporal.NewSet(p.conditions),
		way: make([]uint32, vars), key: make([]uint64, g.shape.words), places: map[uint32]int{},
	}
}

// observe evaluates all conditions for the steps from a state. If one runs into a mistake, at is the place of the step to which this happens, or -1 if it is about the state.
func (o *observer) observe(state uint32) (at int, err error) {
	load := func(number uint32, row []uint32, st exec.State) {
		o.g.shape.unpack(row, o.g.key(number))
		o.s.vars.values(st, row, o.g.shape.columns)
	}
	load(state, o.row, o.state)
	o.At(o.state)
	clear(o.stay)
	for _, c := range o.p.holds {
		is, err := o.True(c.part.Cond, c.locals)
		if err != nil {
			return -1, err
		}
		if is {
			o.stay.Add(c.number)
		}
	}
	next := o.g.Next(state)
	// A state can have very many next states, so both loops can take long, and the first one much memory.
	for len(o.rows) < len(next) {
		if o.s.halted() {
			return -1, exec.ErrStopped
		}
		o.rows, o.states = append(o.rows, make([]uint32, len(o.row))), append(o.states, make(exec.State, len(o.row)))
		o.steps = append(o.steps, temporal.NewSet(o.p.conditions))
	}
	for i, to := range next {
		if o.s.halted() {
			return -1, exec.ErrStopped
		}
		load(to, o.rows[i], o.states[i])
		copy(o.steps[i], o.stay)
	}
	changes := func(vars []*core.Var, i int) bool {
		return slices.ContainsFunc(vars, func(v *core.Var) bool { return o.row[v.Index] != o.rows[i][v.Index] })
	}
	for _, c := range o.p.steps {
		if c.part.Keep {
			o.stay.Add(c.number)
		}
	}
	for i := range next {
		if o.s.halted() {
			return -1, exec.ErrStopped
		}
		o.Toward(o.states[i])
		for _, c := range o.p.steps {
			// Nothing asks for the condition if the variables stay the same.
			is := c.part.Keep
			if changes(c.part.Vars, i) {
				if is, err = o.True(c.part.Cond, c.locals); err != nil {
					return i, err
				}
			}
			if is {
				o.steps[i].Add(c.number)
			}
		}
	}
	clear(o.places)
	// There can be hundreds of these, so they share one function.
	number, can := 0, false
	way := func(to exec.State) {
		can = true
		o.taken(next, to, number+1)
	}
	for _, c := range o.p.fair {
		number, can = c.number, false
		if err := o.Ways(c.part, c.locals, way); err != nil {
			return -1, err
		}
		if can {
			o.stay.Add(c.number)
			for i := range next {
				o.steps[i].Add(c.number)
			}
		}
	}
	return 0, nil
}

// manyNext is how many states after a state are worth a map.
const manyNext = 16

// taken notes a condition for the steps that do the same as a way to take an action. A variable of the way is nil if it can have any value.
func (o *observer) taken(next []uint32, way exec.State, condition int) {
	open := false
	for v, x := range way {
		ok := true
		if x == nil {
			o.way[v], open = noNumber, true
		} else if x == o.state[v] {
			o.way[v] = o.row[v]
		} else if o.way[v], ok = o.s.vars[v].find(x); !ok {
			// No state has this value.
			return
		}
	}
	if open || len(next) <= manyNext {
		for i := range next {
			if o.fits(i) {
				o.steps[i].Add(condition)
			}
		}
		return
	}
	if len(o.places) == 0 {
		for i, to := range next {
			o.places[to] = i
		}
	}
	o.g.shape.pack(o.key, o.way)
	if to, ok := o.g.look(o.key); ok {
		if i, ok := o.places[to]; ok {
			o.steps[i].Add(condition)
		}
	}
}

// fits reports whether a state after the current one has the values of the way.
func (o *observer) fits(i int) bool {
	for v, n := range o.way {
		if n != noNumber && n != o.rows[i][v] {
			return false
		}
	}
	return true
}

// kinds gives the different sets of conditions their numbers.
type kinds struct {
	mu   sync.Mutex
	of   map[string]uint32
	sets []temporal.Set
}

func (k *kinds) add(key string, set temporal.Set) uint32 {
	k.mu.Lock()
	defer k.mu.Unlock()
	n, ok := k.of[key]
	if !ok {
		n = uint32(len(k.sets))
		k.of[key], k.sets = n, append(k.sets, slices.Clone(set))
	}
	return n
}

// appendKey appends the bytes of a set.
func appendKey(key []byte, set temporal.Set) []byte {
	for _, word := range set {
		key = binary.LittleEndian.AppendUint64(key, word)
	}
	return key
}

// known is what a goroutine knows of kinds.
type known struct {
	all *kinds
	of  map[string]uint32
	key []byte
}

func (k *known) number(set temporal.Set) uint32 {
	k.key = appendKey(k.key[:0], set)
	n, ok := k.of[string(k.key)]
	if !ok {
		key := string(k.key)
		n = k.all.add(key, set)
		k.of[key] = n
	}
	return n
}

// observe evaluates a property for all steps. If there is a mistake, it returns the states with one.
func (s *search) observe(ctx context.Context, g *Graph, p *property) (*temporal.Graph, []uint32, error) {
	n := g.Len()
	if s.noRoom(4 * n); s.halted() {
		return nil, nil, s.stopped(ctx)
	}
	out := &temporal.Graph{To: g.next, End: g.end, Kinds: make([][]uint32, len(g.next)), Stay: make([]uint32, n)}
	all := &kinds{of: map[string]uint32{}}
	wrong := make([][]uint32, len(s.workers))
	s.chunks(n, func(w *worker) func(chunk, from, to int) {
		o := s.observer(w.Worker, g, p)
		known := &known{all: all, of: map[string]uint32{}}
		return func(c, from, to int) {
			kinds := make([]uint32, 0, len(g.next[c]))
			for i := from; i < to; i++ {
				if s.halted() {
					return
				}
				if _, err := o.observe(uint32(i)); err != nil {
					if err != exec.ErrStopped {
						wrong[w.number] = append(wrong[w.number], uint32(i))
					}
					continue
				}
				out.Stay[i] = known.number(o.stay)
				for k := range g.Next(uint32(i)) {
					kinds = append(kinds, known.number(o.steps[k]))
				}
			}
			out.Kinds[c] = kinds
		}
	})
	if err := s.stopped(ctx); err != nil {
		return nil, nil, err
	}
	out.True = all.sets
	return out, slices.Concat(wrong...), nil
}

// simplify returns a function that writes conditions with fewer different ones: one that is the same as another one for all steps, or always true or false, goes away. This happens often, since a property can
// have the same definition in several places, and it saves a lot of cases.
func simplify(g *temporal.Graph, conditions int, stop temporal.Stop) (func(*temporal.Formula) *temporal.Formula, error) {
	by := make([]*temporal.Formula, conditions)
	first := map[string]*temporal.Formula{}
	for i := range by {
		if err := stop(0); err != nil {
			return nil, err
		}
		column := temporal.NewSet(len(g.True))
		trues := 0
		for k, set := range g.True {
			if set.Has(i) {
				column.Add(k)
				trues++
			}
		}
		key := string(appendKey(nil, column))
		same := first[key]
		switch {
		case trues == 0:
			same = temporal.False
		case trues == len(g.True):
			same = temporal.True
		case same == nil:
			same = temporal.Cond(i)
			first[key] = same
		}
		by[i] = same
	}
	done := map[*temporal.Formula]*temporal.Formula{}
	var write func(f *temporal.Formula) *temporal.Formula
	write = func(f *temporal.Formula) *temporal.Formula {
		if f.Op == temporal.OpCond {
			return by[f.Cond]
		}
		out := done[f]
		if out == nil {
			out = &temporal.Formula{Op: f.Op}
			for _, a := range f.Args {
				out.Args = append(out.Args, write(a))
			}
			done[f] = out
		}
		return out
	}
	return write, nil
}

// temporal decides the temporal properties.
func (s *search) temporal(ctx context.Context, r *Result) error {
	if len(s.o.Temporal) == 0 {
		return nil
	}
	graph, err := s.graph(ctx)
	if err != nil {
		return err
	}
	order := byName(graph.Vars)
	stop := func(bytes int) error {
		if s.noRoom(bytes); s.halted() {
			return exec.ErrStopped
		}
		return nil
	}
	if err := temporal.Stop(stop).Room(4 * graph.Initial); err != nil {
		return s.stopped(ctx)
	}
	initial := make([]uint32, graph.Initial)
	for i := range initial {
		initial[i] = uint32(i)
	}
	// So the answer does not depend on the numbers.
	slices.SortFunc(initial, func(a, b uint32) int { return graph.compare(order, a, b) })
	full := false
	for _, c := range s.o.Temporal {
		answer, err := s.decide(ctx, graph, initial, stop, c)
		if ctx.Err() != nil && err != nil {
			return ctx.Err()
		}
		switch {
		case err == nil:
			// If there is an answer, a limit came only after it, when goint was about to look for more.
			r.Temporal[c] = answer
			if s.o.SharedHeap && answer.Limit == HeapLimit {
				// The next call looks at the fairness again, and at all other properties.
				return errFull
			}
		case s.stopped(ctx) == errFull:
			if s.o.SharedHeap {
				return errFull
			}
			full = true
		default:
			e := (*SpecError)(nil)
			if !errors.As(err, &e) {
				e = &SpecError{Property: c, Err: err, Trace: &Trace{Vars: s.model.Vars}}
			}
			r.Temporal[c] = &Answer{Mistake: e}
		}
		// The others have answers of their own. The memory for this property is free again, and what it needed says nothing about the next one. The limit can come at any moment, also just now.
		if err := s.goOn(ctx); err != nil {
			return err
		}
	}
	if full {
		s.end(HeapLimit)
		return errFull
	}
	return nil
}

// goOn watches the memory anew after something that can have come to a limit, and whose memory is free again.
func (s *search) goOn(ctx context.Context) error {
	s.rest()
	if err := s.resume(ctx); err != nil {
		return err
	}
	s.watch()
	return nil
}

// decide decides one temporal property. initial has the initial states in an order that does not depend on their numbers.
func (s *search) decide(ctx context.Context, graph *Graph, initial []uint32, stop temporal.Stop, c int) (*Answer, error) {
	f := s.program.Conditions[c].Formula
	p, err := expand(s.workers[0].Worker, c, f)
	if err != nil {
		return nil, s.explain(err, func(x *exec.Explainer) error {
			return x.Part(func(w *exec.Worker) error { _, err := expand(w, c, f); return err })
		})
	}
	g, wrong, err := s.observe(ctx, graph, p)
	if err != nil {
		return nil, err
	}
	if len(wrong) > 0 {
		return nil, s.temporalMistake(graph, p, wrong)
	}
	g.Initial = initial
	write, err := simplify(g, p.conditions, stop)
	if err != nil {
		return nil, err
	}
	formula := write(p.formula)
	full := false
	loop, err := s.broken(g, formula, stop, func(err error, out bool) bool {
		switch {
		case errors.Is(err, temporal.ErrTooLarge):
		case s.stopped(ctx) == errFull:
			if out {
				if full = true; s.o.SharedHeap {
					return false
				}
			}
		default:
			// This is a mistake, and more memory does not change it.
			full = false
			return false
		}
		return s.goOn(ctx) == nil
	})
	if err != nil {
		if full {
			// More memory could give an answer, whatever the other turns say.
			s.end(HeapLimit)
		}
		return nil, err
	}
	if loop != nil {
		// This is an answer, so what shows it must not end at a limit.
		loop = withoutStays(loop)
		if err := loop.Check(g, formula, s.canceled); err != nil {
			return nil, fmt.Errorf("goint has found an answer that is wrong. This is a bug of goint: %w", err)
		}
		violated, err := s.follow(graph, loop.States, loop)
		if err != nil {
			return nil, err
		}
		return &Answer{Violated: violated}, nil
	}
	// The last look at the memory can have seen that of another way that was in a pause.
	if err := s.goOn(ctx); err != nil {
		return nil, err
	}
	answer := &Answer{}
	for _, fair := range p.assumed() {
		var parts []*temporal.Formula
		for _, f := range fair {
			parts = append(parts, write(f))
		}
		path, err := s.unfair(g, temporal.And(parts...), stop)
		// These say nothing against the answer. A property can hold without a look at its assumptions.
		if errors.Is(err, temporal.ErrTooLarge) {
			answer.Unclear = true
			continue
		}
		if err == exec.ErrStopped {
			answer.Unclear, answer.Limit = true, HeapLimit
			break
		}
		if err != nil {
			return nil, err
		}
		if path != nil {
			if answer.Unfair, err = s.follow(graph, path, nil); err != nil {
				return nil, err
			}
			break
		}
	}
	return answer, nil
}

// canceled is a temporal.Stop for something that must not end at a limit, but only with the context.
func (s *search) canceled(int) error {
	if s.stop.Load() {
		return exec.ErrStopped
	}
	return nil
}

// withoutStays leaves out the steps in which nothing happens, unless this goes on forever. They make no difference to a property: orKeep is true for them, and mustChange is false, and so is what fairness
// asks of a step.
func withoutStays(l *temporal.Loop) *temporal.Loop {
	out := &temporal.Loop{}
	for i, state := range l.States {
		if i == l.Back {
			// If the state before it is the same, the loop can begin there, unless that is all there is.
			out.Back = len(out.States)
			if i > 0 && l.States[i-1] == state {
				out.Back--
			}
		}
		if i == 0 || l.States[i-1] != state {
			out.States = append(out.States, state)
		}
	}
	if last := len(out.States) - 1; last > out.Back && out.States[last] == out.States[out.Back] {
		out.States = out.States[:last]
	}
	return out
}

// temporalMistake returns the mistake that a property runs into, for a state with the fewest steps to it.
func (s *search) temporalMistake(g *Graph, p *property, wrong []uint32) error {
	w := s.workers[0]
	// The row of the worker belongs to the state that it looked at last.
	row := make([]uint32, len(s.vars))
	level := noNumber
	var nearest []uint32
	for _, state := range wrong {
		if err := s.canceled(0); err != nil {
			return err
		}
		tag, _ := w.a.tag(s.states.shape, s.states.runs, g.key(state))
		if tag < level {
			level, nearest = tag, nil
		}
		if tag == level {
			nearest = append(nearest, state)
		}
	}
	t := s.states.like()
	for _, state := range nearest {
		if err := s.canceled(0); err != nil {
			return err
		}
		g.shape.unpack(row, g.key(state))
		t.add(0, row)
	}
	e := &SpecError{Property: p.condition}
	e.Trace = s.trace(t, int(level), func(state exec.State) {
		key := make([]uint64, g.shape.words)
		s.vars.find(row, state, nil, nil)
		g.shape.pack(key, row)
		number := g.find(key)
		at, err := s.observer(w.Worker, g, p).observe(number)
		if err == nil {
			panic("goint: a mistake does not come up again")
		}
		e.Err = s.explain(err, func(x *exec.Explainer) error {
			return x.Part(func(w *exec.Worker) error {
				_, err := s.observer(w, g, p).observe(number)
				return err
			})
		})
		if at >= 0 {
			// The mistake is in a condition on this step.
			to := s.valuesOf(g, g.Next(number)[at])
			e.Trace.States, e.Trace.Steps = append(e.Trace.States, to), append(e.Trace.Steps, s.between(state, to))
		}
	})
	return e
}

func (s *search) valuesOf(g *Graph, state uint32) exec.State {
	out := make(exec.State, len(s.vars))
	for v := range out {
		out[v], _ = g.Value(state, v)
	}
	return out
}

// follow returns the trace that goes through some states, and then maybe back to one of them forever. As with other traces, no limit on memory ends this.
func (s *search) follow(g *Graph, states []uint32, loop *temporal.Loop) (*Trace, error) {
	t := &Trace{Vars: s.model.Vars}
	var before exec.State
	for _, number := range states {
		// With many assumptions, a loop can go through millions of states.
		if err := s.canceled(0); err != nil {
			return nil, err
		}
		state := s.valuesOf(g, number)
		t.States, t.Steps = append(t.States, state), append(t.Steps, s.between(before, state))
		before = state
	}
	if loop != nil {
		t.Loop = &Loop{Back: loop.Back, Step: s.between(before, t.States[loop.Back])}
	}
	return t, nil
}

// between returns what the first step from one state to another does, or nil if there is none. This is so if nothing happens. from is nil for the initial action.
func (s *search) between(from, to exec.State) []exec.Event {
	condition, branches := Step, s.step
	if from == nil {
		condition, branches = Init, s.init
	}
	for i, b := range branches {
		if s.workers[0].Next(b, from, func(next exec.State) {
			if slices.EqualFunc(next, to, value.Equal) {
				panic(exec.ErrFound)
			}
		}) == exec.ErrFound {
			return s.explainTo(condition, i, from, to)
		}
	}
	return nil
}
