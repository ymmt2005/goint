package search

import (
	"maps"
	"slices"

	"github.com/ymmt2005/goint/internal/temporal"
)

// component has nodes between which there can be a loop that meets the condition. It uses only steps without some marks.
type component struct {
	nodes   []uint32
	without temporal.Set
	// some are the marks that a step between the nodes has, and all are those that each of them has.
	some, all temporal.Set
}

// frame is a node on the current path of the search in depth. The next step to look at is the one with the number step, which goes to the node with the free bits in sub.
type frame struct {
	node, sub uint32
	step      int32
	root      bool
}

// These are the values in the array of nodes while a search runs. The components get numbers from the top down, and nodes on the path from firstIndex up.
const (
	// outside is for the nodes that a search inside of another one does not look at.
	outside    = 0
	firstIndex = 2
)

// search looks for components with a loop that meets the condition of the problem. If there is none, prove has got the proof.
func (n *nodes) search() error { return n.order(nil, nil, nil, n.root) }

// done reports whether there is nothing more to do, since there is a loop.
func (n *nodes) done() bool { return n.found && n.fair == nil }

// order finds the strongly connected components, and looks for a loop that meets a condition in each of them. It looks only at the steps without some marks, and some of these are new: if set is nil, at those
// from all nodes to which a path from a start leads, and otherwise at those between the nodes in set.
//
// This is the algorithm of David J. Pearce, "A space-efficient algorithm for finding strongly connected components", without recursion.
func (n *nodes) order(set []uint32, without, avoid temporal.Set, c *condition) error {
	at, unseen, count := n.at, uint32(0), len(n.at)
	if set != nil {
		unseen, count = 1, len(set)
		for _, v := range set {
			at[v] = unseen
		}
	}
	in := n.filter(without)
	top := uint32(count) + firstIndex
	index, number := uint32(firstIndex), top
	var path list[frame]
	// waiting are the nodes that belong to a component whose first node is still on the path.
	var waiting []uint32
	// more has the components with more to show, by their numbers.
	more := map[uint32]*component{}

	enter := func(v uint32) {
		at[v] = index
		index++
		path.add(frame{node: v, step: -1, root: true})
	}
	// leave ends with the last node of the path.
	leave := func() (err error) {
		f := *path.at(path.len() - 1)
		path.drop()
		if !f.root {
			waiting, err = temporal.Append(n.stop, waiting, f.node)
			return err
		}
		first := len(waiting)
		for first > 0 && at[waiting[first-1]] >= at[f.node] {
			first--
		}
		if waiting, err = temporal.Append(n.stop, waiting, f.node); err != nil {
			return err
		}
		nodes := waiting[first:]
		for _, v := range nodes {
			at[v] = number
		}
		index -= uint32(len(nodes))
		some, all := n.some, n.all
		n.components++
		none := true
		for _, v := range nodes {
			if err := n.steps(v, &in, func(to, rule uint32) bool {
				if r := &n.rules[rule]; at[to] == number && r.component != n.components {
					n.work += n.words
					r.component = n.components
					marks := n.marksOf(rule)
					if none {
						none = false
						copy(some, marks)
						copy(all, marks)
					}
					for i, w := range marks {
						some[i] |= w
						all[i] &= w
					}
				}
				return len(nodes) > 1 || to>>n.free == v>>n.free
			}); err != nil {
				return err
			}
		}
		if !none {
			p, err := n.plan(c, some, all)
			if err != nil {
				return err
			}
			switch p.value {
			case isTrue:
				if err := n.meet(&component{nodes, without, slices.Clone(some), slices.Clone(all)}); err != nil {
					return err
				}
			case unknown:
				// The nodes come later.
				if err := n.stop.Room(4 * len(nodes)); err != nil {
					return err
				}
				more[number] = &component{make([]uint32, 0, len(nodes)), without, slices.Clone(some), slices.Clone(all)}
			}
		}
		number--
		waiting = waiting[:first]
		return nil
	}
	run := func(v uint32) error {
		if at[v] != unseen {
			return nil
		}
		enter(v)
	next:
		for path.len() > 0 {
			f := path.at(path.len() - 1)
			state, low := f.node>>n.free, f.node&(1<<n.free-1)
			tos, kinds := n.graph.Steps(state)
			for ; int(f.step) < len(tos); f.step++ {
				to, kind := state, n.graph.Stay[state]
				if f.step >= 0 {
					to, kind = tos[f.step], kinds[f.step]
				}
				if err := n.tick(1); err != nil {
					return err
				}
				rule := n.class[kind]<<n.free | low
				if !n.passes(&in, rule) {
					continue
				}
				r := &n.rules[rule]
				for {
					w := to<<n.free | r.ones | f.sub
					if at[w] == unseen {
						// The search comes back to the same step after this node.
						enter(w)
						continue next
					}
					if at[w] != outside && at[w] < at[f.node] {
						at[f.node], f.root = at[w], false
					}
					if f.sub = (f.sub - r.free) & r.free; f.sub == 0 {
						break
					}
					if err := n.tick(1); err != nil {
						return err
					}
				}
			}
			if err := leave(); err != nil {
				return err
			}
		}
		return nil
	}

	if set == nil {
		if err := n.starts(run); err != nil {
			return err
		}
	} else {
		for _, v := range set {
			if err := run(v); err != nil {
				return err
			}
		}
	}
	if n.done() {
		return nil
	}

	// The first component is number 1. The nodes with more to show come in order here.
	last, inside := uint32(0), (*component)(nil)
	place := func(v uint32) uint32 {
		c := at[v]
		if len(more) > 0 {
			if c != last {
				last, inside = c, more[c]
			}
			if inside != nil {
				inside.nodes = append(inside.nodes, v)
			}
		}
		return top - c + 1
	}
	if set == nil {
		for v, c := range at {
			if err := n.tick(1); err != nil {
				return err
			}
			if c != 0 {
				at[v] = place(uint32(v))
			}
		}
		if err := n.showPaths(); err != nil {
			return err
		}
		if n.fair != nil {
			if err := n.stop.Room(4 * len(at)); err != nil {
				return err
			}
			n.first = slices.Clone(at)
		}
		clear(at)
	} else {
		if len(set) > cap(n.number) {
			if err := n.stop.Room(4 * len(set)); err != nil {
				return err
			}
			n.number = make([]uint32, 0, len(set))
		}
		n.number = n.number[:0]
		for _, v := range set {
			n.number = append(n.number, place(v))
		}
		for _, v := range set {
			at[v] = outside
		}
		if err := n.show(temporal.Step{Rule: temporal.Avoid, Number: n.number, Marks: avoid}); err != nil {
			return err
		}
	}
	for _, number := range slices.Backward(slices.Sorted(maps.Keys(more))) {
		// The search in a component can have another one inside of it, and so on. So each of them forgets its nodes as soon as it can.
		part := more[number]
		delete(more, number)
		if err := n.settle(part, c); err != nil || n.done() {
			return err
		}
	}
	return nil
}

// showPaths gives the first numbers to the checker.
func (n *nodes) showPaths() error {
	formulas := func(ids []id) (all []*temporal.Formula) {
		for _, i := range ids {
			all = append(all, n.list[i].formula)
		}
		return all
	}
	return n.show(temporal.Step{Rule: temporal.Paths, Number: n.at, Nodes: &temporal.Nodes{Parts: formulas(n.parts), Fixed: formulas(n.fixed), Often: formulas(n.often)}})
}

// meet notes a component with a loop that meets the condition.
func (n *nodes) meet(c *component) error {
	n.found = true
	if n.fair != nil {
		// One node is enough, since each other one leads to it.
		n.fair.Add(int(c.nodes[0]))
	} else if len(c.nodes) > 1 {
		if err := n.stop.Room(4 * len(c.nodes)); err != nil {
			return err
		}
		c.nodes = slices.Clone(c.nodes)
		var err error
		n.good, err = temporal.Append(n.stop, n.good, c)
		return err
	}
	return nil
}

// settle looks for a loop that meets a condition in a component for which this is not clear.
func (n *nodes) settle(in *component, c *condition) error {
	p, err := n.plan(c, in.some, in.all)
	if err != nil {
		return err
	}
	if p.avoid != nil {
		without := slices.Clone(p.avoid)
		without.AddAll(in.without)
		return n.order(in.nodes, without, p.avoid, c)
	}
	if err := n.show(temporal.Step{Rule: temporal.Choose, On: n.list[c.or[p.at].term].formula}); err != nil {
		return err
	}
	for part := range n.list[c.or[p.at].term].args {
		// With all marks of the steps, each part is false. So no condition is true here at once.
		left := n.left(c, p, part)
		if p, err := n.plan(left, in.some, in.all); err != nil {
			return err
		} else if p.value == isFalse || n.hasNote(left) {
			continue
		}
		if err := n.settle(in, left); err != nil || n.done() {
			return err
		}
	}
	return nil
}
