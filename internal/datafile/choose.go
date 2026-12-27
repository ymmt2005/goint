package datafile

import (
	"slices"

	"github.com/ymmt2005/goint/internal/check"
)

// choose returns runs that together have every value that some variable has in a state. They are lists of states, and start in state 0. A run goes on to the nearest state with a new
// value, again and again, until it can reach none. Of several states that are equally near, the first in breadth-first order counts, with the next states in the order of the graph.
func choose(stop func() error, g *check.Graph, variable int) (runs [][]uint32, values int, err error) {
	of := func(state uint32) uint32 {
		_, number := g.Value(state, variable)
		return number
	}
	c := &chooser{stop: stop, g: g, of: of, covered: map[uint32]bool{of(0): true}, passed: make([]int, g.Len()), dead: make([]bool, g.Len())}
	// A search from state 0 always sees the states in the same order, and what it has passed stays covered. So it goes on where it ended the last time.
	first, again := newSearch(g.Len()), newSearch(g.Len())
	first.start(0)
	for {
		run := []uint32{0}
		way, err := c.nearest(first)
		for ; way != nil; way, err = c.nearest(again) {
			for _, s := range way {
				// Long runs can need more than the search.
				if err := c.look(); err != nil {
					return nil, 0, err
				}
				c.covered[of(s)] = true
			}
			run = append(run, way...)
			again.start(run[len(run)-1])
		}
		if err != nil {
			return nil, 0, err
		}
		if len(run) == 1 {
			return runs, len(c.covered), nil
		}
		runs = append(runs, run)
	}
}

type chooser struct {
	// stop returns an error if there is no time or no memory left. looked counts steps, to call it now and then.
	stop   func() error
	looked int
	g      *check.Graph
	of     func(state uint32) uint32
	// covered has the values that a run has. passed says how many of the next states of a state, from the first one on, have such a value.
	covered map[uint32]bool
	passed  []int
	// dead has the states from which no new value can be reached, and so never will be. A search leaves them out, or else long runs would take time with the square of the number of states.
	dead []bool
}

// search is a breadth-first search over the states with covered values.
type search struct {
	// number is that of the search. seen has the last one that saw a state, and from the state before it.
	number     uint32
	seen, from []uint32
	// queue has the states to go on from, and at is the place of the next one.
	queue []uint32
	at    int
}

func newSearch(states int) *search {
	return &search{seen: make([]uint32, states), from: make([]uint32, states)}
}

func (s *search) start(state uint32) {
	s.number++
	s.seen[state] = s.number
	s.queue = append(s.queue[:0], state)
	s.at = 0
}

// nearest returns the way to the nearest state with a new value, without the state that the search starts from. It is nil if there is none.
func (c *chooser) nearest(s *search) ([]uint32, error) {
	for ; s.at < len(s.queue); s.at++ {
		here := s.queue[s.at]
		next := c.g.Next(here)
		// If one of them is new, the others do not matter now. The search is here again when it goes on.
		for i := c.passed[here]; i < len(next); i++ {
			if err := c.look(); err != nil {
				return nil, err
			}
			if c.covered[c.of(next[i])] {
				c.passed[here] = i + 1
				continue
			}
			way := []uint32{next[i]}
			for p := here; p != s.queue[0]; p = s.from[p] {
				way = append(way, p)
			}
			slices.Reverse(way)
			return way, nil
		}
		for _, to := range next {
			if err := c.look(); err != nil {
				return nil, err
			}
			if s.seen[to] != s.number && !c.dead[to] {
				s.seen[to], s.from[to] = s.number, here
				s.queue = append(s.queue, to)
			}
		}
	}
	for _, state := range s.queue {
		c.dead[state] = true
	}
	return nil, nil
}

func (c *chooser) look() error {
	if c.looked++; c.looked%1024 == 0 {
		return c.stop()
	}
	return nil
}
