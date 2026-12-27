package check

import (
	"cmp"
	"context"
	"errors"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/value"
)

// Graph has all states of a spec, and the steps between them. The states have numbers from 0. The initial ones come first.
type Graph struct {
	Vars []string
	// Initial is how many initial states there are.
	Initial int

	store  *store
	states []ref
	// next has the states after state i from first[i] up to first[i+1].
	next  []uint32
	first []int
	// byName has the numbers of the variables in the order of the names that they are declared with. The order in Vars is that in which the spec uses them.
	byName []int
}

// Len returns how many states there are.
func (g *Graph) Len() int { return len(g.states) }

// Next returns the states that a step leads to from a state, each of them once. Their order is that of their values, one variable after another by the name of its declaration, without those of modules and
// instances. So it depends on the states and the steps only, and not on how the spec writes them. Do not change it.
func (g *Graph) Next(state uint32) []uint32 { return g.next[g.first[state]:g.first[state+1]] }

// Declared returns the name that a variable is declared with, without those of modules and instances.
func Declared(variable string) string { return variable[strings.LastIndex(variable, ":")+1:] }

// Value returns the value of a variable in a state, and its number. Two values of a variable are equal if and only if their numbers are. The numbers mean nothing else, and differ from run to run.
func (g *Graph) Value(state uint32, variable int) (v value.Value, number uint32) {
	number = g.store.row(g.states[state])[variable]
	return g.store.vars[variable].value(number), number
}

// Visit is Run, and also returns the graph if the search visited every state.
func Visit(ctx context.Context, p *core.Program, o Options) (*Result, *Graph, error) {
	s, r, err := runSearch(ctx, p, o, true)
	if err != nil || !r.Complete {
		return r, nil, err
	}
	g, err := s.makeGraph(ctx)
	return r, g, err
}

// taken is a step that a worker took.
type taken struct{ from, to ref }

func (s *search) makeGraph(ctx context.Context) (*Graph, error) {
	g := &Graph{Vars: s.model.Vars, Initial: s.initial, store: s.store, states: s.visited}
	for i := range g.Vars {
		g.byName = append(g.byName, i)
	}
	slices.SortFunc(g.byName, func(a, b int) int {
		return cmp.Or(strings.Compare(Declared(g.Vars[a]), Declared(g.Vars[b])), strings.Compare(g.Vars[a], g.Vars[b]))
	})
	// numbers has the number of each state, by its place in the store.
	var numbers [shardCount][]uint32
	for i := range numbers {
		numbers[i] = make([]uint32, s.store.shards[i].rows.n)
	}
	if uint64(len(g.states)) >= 1<<32 {
		return nil, errors.New("there are more than 2^32 states")
	}
	for i, r := range g.states {
		numbers[r%shardCount][r>>shardBits] = uint32(i)
	}
	number := func(r ref) uint32 { return numbers[r%shardCount][r>>shardBits] }

	g.first = make([]int, len(g.states)+1)
	for _, w := range s.workers {
		for _, t := range w.taken {
			g.first[number(t.from)+1]++
		}
	}
	for i := range g.states {
		g.first[i+1] += g.first[i]
	}
	g.next = make([]uint32, g.first[len(g.states)])
	end := slices.Clone(g.first)
	for _, w := range s.workers {
		for _, t := range w.taken {
			from := number(t.from)
			g.next[end[from]] = number(t.to)
			end[from]++
		}
		w.taken = nil
	}

	// All workers sort. Then the lists move together, since a state can come after another one in several ways.
	size := make([]int, len(g.states))
	if _, err := s.each(ctx, g.states, func(_ *worker, i int) error {
		next := g.next[g.first[i]:g.first[i+1]]
		slices.SortFunc(next, g.compare)
		size[i] = len(slices.Compact(next))
		return nil
	}); err != nil {
		return nil, err
	}
	to := 0
	for i, n := range size {
		from := g.first[i]
		g.first[i] = to
		to += copy(g.next[to:], g.next[from:from+n])
	}
	g.first[len(g.states)] = to
	g.next = slices.Clip(g.next[:to])
	return g, nil
}

func (g *Graph) compare(a, b uint32) int {
	x, y := g.store.row(g.states[a]), g.store.row(g.states[b])
	for _, i := range g.byName {
		if x[i] != y[i] {
			return value.Compare(g.store.vars[i].value(x[i]), g.store.vars[i].value(y[i]))
		}
	}
	return 0
}
