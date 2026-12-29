package check

import (
	"cmp"
	"context"
	"math"
	"slices"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// Graph has all states of a spec, and the steps between them. The states have numbers from 0. The initial ones come first.
type Graph struct {
	Vars []string
	// Initial is how many initial states there are.
	Initial int

	vars variables
	// keys has the states. Those before initial are sorted, and so are the others.
	shape *shape
	keys  []uint64
	// fields has the place of each variable in a key.
	fields []field
	// next has the states after graphChunk states in one list, and end where those after each state end in it.
	next [][]uint32
	end  []uint32
}

// Len returns how many states there are.
func (g *Graph) Len() int { return len(g.keys) / g.shape.words }

func (g *Graph) key(state uint32) []uint64 {
	k := g.shape.words
	return g.keys[int(state)*k : int(state+1)*k]
}

// find returns the number of a state from its key.
func (g *Graph) find(key []uint64) uint32 {
	n, ok := g.look(key)
	if !ok {
		panic("goint: a step leads to a state that the search did not find")
	}
	return n
}

// look is find for a state that may not be there.
func (g *Graph) look(key []uint64) (uint32, bool) {
	k := len(key)
	initial := g.Initial * k
	at := firstNotLess(g.keys[:initial], key)
	if at == initial || compareKeys(g.keys[at:at+k], key) != 0 {
		at = initial + firstNotLess(g.keys[initial:], key)
	}
	if at == len(g.keys) || compareKeys(g.keys[at:at+k], key) != 0 {
		return 0, false
	}
	return uint32(at / k), true
}

// Next returns the states that a step leads to from a state, each of them once. Their order is that of their values, one variable after another by the name of its declaration, without those of modules and
// instances. So it depends on the states and the steps only, and not on how the spec writes them. Do not change it.
func (g *Graph) Next(state uint32) []uint32 {
	from := uint32(0)
	if state%graphChunk > 0 {
		from = g.end[state-1]
	}
	return g.next[state/graphChunk][from:g.end[state]]
}

// graphChunk is how many states a worker looks at in one go, for a graph.
const graphChunk = 64

// Declared returns the name that a variable is declared with, without those of modules and instances.
func Declared(variable string) string { return variable[strings.LastIndex(variable, ":")+1:] }

// byName returns the numbers of variables in the order of the names that they are declared with. The order in a program is that in which the spec uses them.
func byName(vars []string) []int {
	order := make([]int, len(vars))
	for i := range order {
		order[i] = i
	}
	slices.SortFunc(order, func(a, b int) int {
		return cmp.Or(strings.Compare(Declared(vars[a]), Declared(vars[b])), strings.Compare(vars[a], vars[b]))
	})
	return order
}

// Value returns the value of a variable in a state, and its number. Two values of a variable are equal if and only if their numbers are. The numbers mean nothing else, and differ from run to run.
func (g *Graph) Value(state uint32, variable int) (v value.Value, number uint32) {
	number = g.fields[variable].of(g.key(state))
	return g.vars[variable].value(number), number
}

// Visit is Run, and also returns the graph, or nil after a limit. It does not decide temporal properties.
func Visit(ctx context.Context, p *core.Program, o Options) (*Result, *Graph, error) {
	var g *Graph
	_, r, err := runSearch(ctx, p, o, func(s *search, _ *Result) (err error) {
		g, err = s.graph(ctx)
		return err
	})
	return r, g, err
}

// graph runs the initial action and every step again. The search does not note the steps, and leaves many out. A state that it did not find would be a bug, and makes this panic: a proof counts on all of them.
func (s *search) graph(ctx context.Context) (*Graph, error) {
	t := s.states
	for len(t.runs) > 1 {
		last := len(t.runs) - 1
		t.runs[last-1] = t.merge(t.runs[last-1], t.runs[last])
		t.runs = slices.Delete(t.runs, last, last+1)
	}
	g := &Graph{Vars: s.model.Vars, vars: s.vars, shape: t.shape, fields: make([]field, len(s.vars))}
	for i, v := range t.shape.columns {
		g.fields[v] = t.shape.fields[i]
	}
	if t.n >= math.MaxUint32 {
		s.end(StoreLimit)
		return nil, errFull
	}
	k, order := t.shape.words, byName(g.Vars)
	g.Initial = s.initial
	if s.noRoom(t.n * (k*8 + 4)); s.halted() {
		return nil, s.stopped(ctx)
	}
	g.keys = make([]uint64, t.n*k)
	initial, others := g.keys[:g.Initial*k], g.keys[g.Initial*k:]
	t.keysOf(t.runs, func(key []uint64, tag uint32) {
		if tag == 0 {
			initial = initial[copy(initial, key):]
		} else {
			others = others[copy(others, key):]
		}
	})

	first := s.workers[0]
	key := make([]uint64, k)
	for _, b := range s.init {
		if err := first.Next(b, nil, func(st exec.State) {
			known := s.vars.find(first.next, st, nil, nil)
			if known {
				g.shape.pack(key, first.next)
				var at uint32
				at, known = g.look(key)
				known = known && int(at) < g.Initial
			}
			if !known {
				panic("goint: the initial action leads to a state that the search did not find")
			}
			s.halted()
		}); err != nil {
			return nil, cmp.Or(s.stopped(ctx), err)
		}
	}

	n := g.Len()
	g.next, g.end = make([][]uint32, (n+graphChunk-1)/graphChunk), make([]uint32, n)
	errs := make([]error, len(s.workers))
	s.chunks(n, func(w *worker) func(chunk, from, to int) {
		var after []uint32
		key := make([]uint64, k)
		add := func(st exec.State) {
			// Every step needs memory.
			s.halted()
			s.vars.number(w.next, st, w.state, w.row)
			g.shape.pack(key, w.next)
			after = append(after, g.find(key))
		}
		return func(c, from, to int) {
			for i := from; i < to && !s.stop.Load(); i++ {
				g.shape.unpack(w.row, g.key(uint32(i)))
				s.vars.values(w.state, w.row, g.shape.columns)
				after = after[:0]
				for _, b := range s.step {
					if err := w.Next(b, w.state, add); err != nil {
						errs[w.number] = err
						s.stop.Store(true)
						return
					}
				}
				// Several steps can lead to the same state.
				slices.Sort(after)
				after = slices.Compact(after)
				slices.SortFunc(after, func(a, b uint32) int { return g.compare(order, a, b) })
				g.next[c] = append(g.next[c], after...)
				g.end[i] = uint32(len(g.next[c]))
			}
			g.next[c] = tight(g.next[c])
		}
	})
	if err := s.stopped(ctx); err != nil {
		return nil, err
	}
	if err := cmp.Or(errs...); err != nil {
		return nil, err
	}
	return g, nil
}

// chunks shares the states of a graph among all workers, until the search has to stop. begin returns what a worker does with a chunk: with its number, and the states in it.
func (s *search) chunks(states int, begin func(w *worker) func(chunk, from, to int)) {
	var next atomic.Int64
	var wg sync.WaitGroup
	for _, w := range s.workers {
		wg.Go(func() {
			do := begin(w)
			for c := int(next.Add(1)) - 1; c*graphChunk < states && !s.stop.Load(); c = int(next.Add(1)) - 1 {
				do(c, c*graphChunk, min((c+1)*graphChunk, states))
			}
		})
	}
	wg.Wait()
}

func (g *Graph) compare(order []int, a, b uint32) int {
	for _, i := range order {
		x, n := g.Value(a, i)
		if y, m := g.Value(b, i); n != m {
			return value.Compare(x, y)
		}
	}
	return 0
}
