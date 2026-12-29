package temporal

import (
	"errors"
	"fmt"
	"slices"
)

// Check returns an error if a loop is no behavior of the graph, or if the formula is true for it. If stop returns an error, Check gives up with it.
func (l Loop) Check(g *Graph, f *Formula, stop Stop) error {
	n := len(l.States)
	if n == 0 || l.Back < 0 || l.Back >= n {
		return errors.New("the loop goes back to no state")
	}
	if !slices.Contains(g.Initial, l.States[0]) {
		return errors.New("the first state is not an initial one")
	}
	// kinds has the kind of the step after each place.
	if err := stop.Room(4 * n); err != nil {
		return err
	}
	kinds := make([]uint32, n)
	for i, s := range l.States {
		next := l.States[l.Back]
		if i+1 < n {
			next = l.States[i+1]
		}
		if s == next {
			kinds[i] = g.Stay[s]
			continue
		}
		to, k := g.Steps(s)
		at := slices.Index(to, next)
		if at < 0 {
			return fmt.Errorf("no step leads from state %d to state %d", s, next)
		}
		kinds[i] = k[at]
	}
	c := loopChecker{loop: l, graph: g, kinds: kinds, stop: stop, known: map[*Formula][]bool{}, uses: map[*Formula]int{}}
	c.count(f)
	v, err := c.values(f)
	if err == nil && v[0] {
		err = errors.New("the property is true for this behavior")
	}
	return err
}

type loopChecker struct {
	loop  Loop
	graph *Graph
	kinds []uint32
	stop  Stop
	// known has the places where a formula is true, and uses how often somebody will still ask for them. A loop can be long, and a property can have many formulas.
	known map[*Formula][]bool
	uses  map[*Formula]int
}

// count adds a use of a formula, and those of its parts. A mistake here could cost time or memory, but not change an answer, since values works out what is not known.
func (c *loopChecker) count(f *Formula) {
	if c.uses[f]++; c.uses[f] == 1 {
		for _, a := range f.Args {
			c.count(a)
		}
	}
}

// values returns the places where a formula is true. The caller must give them back with done.
func (c *loopChecker) values(f *Formula) ([]bool, error) {
	if v, ok := c.known[f]; ok {
		return v, nil
	}
	if err := c.stop.Room(len(c.kinds)); err != nil {
		return nil, err
	}
	var v []bool
	if f.Op == OpCond || len(f.Args) == 0 {
		v = make([]bool, len(c.kinds))
		for i := range v {
			v[i] = f.Op == OpAnd || f.Op == OpCond && c.graph.True[c.kinds[i]].Has(f.Cond)
		}
	}
	for n, a := range f.Args {
		of, err := c.values(a)
		if err != nil {
			return nil, err
		}
		if n == 0 {
			v = slices.Clone(of)
		}
		switch f.Op {
		case OpNot:
			for i := range v {
				v[i] = !of[i]
			}
		case OpAnd:
			for i := range v {
				v[i] = v[i] && of[i]
			}
		case OpOr:
			for i := range v {
				v[i] = v[i] || of[i]
			}
		case OpAlways, OpEventually:
			// All places of the loop have the same places after them, which are those of the loop. Before the loop, each place has itself and what the next one has.
			decides := f.Op == OpEventually
			later := slices.Contains(of[c.loop.Back:], decides)
			for i := len(v) - 1; i >= 0; i-- {
				later = later || of[i] == decides
				v[i] = later == decides
			}
		}
		c.done(a)
		if err := c.stop(0); err != nil {
			return nil, err
		}
	}
	c.known[f] = v
	return v, nil
}

// done ends one use of the values of a formula. After the last one, they are gone.
func (c *loopChecker) done(f *Formula) {
	if c.uses[f]--; c.uses[f] == 0 {
		delete(c.known, f)
	}
}
