package eval

import (
	"maps"
	"slices"
)

// Branch is one way to take an action. An action is an any{} of its branches.
type Branch struct {
	slots int
	// setup sets the slots that the body needs from what is around it.
	setup []func(w *Worker, f frame)
	// args are the arguments that setup evaluates.
	args []*node
	body *node

	// Reads are the places of the variables in a state that the branch depends on. The
	// next states are the same for two states with the same values of these.
	Reads []int
	// path says which part of each any{} around the branch leads to it.
	path map[*node]int
}

// Branches returns the branches of an action, in the order in which the action tries them.
func (m *Model) Branches(action string) []*Branch {
	d := m.defs[action]
	return m.branches(nil, &Branch{slots: d.slots, body: d.body})
}

// branches splits b as far as possible, and appends the results to out.
func (m *Model) branches(out []*Branch, b *Branch) []*Branch {
	n := b.body
	// into returns b with another body, after one more setup.
	into := func(body *node, set func(*Worker, frame), args ...*node) *Branch {
		return &Branch{
			slots: b.slots, body: body, path: b.path,
			setup: append(slices.Clip(b.setup), set), args: append(slices.Clip(b.args), args...),
		}
	}
	switch {
	case !n.action:
	case n.kind == kDef && len(n.def.params) == 0 && !slices.ContainsFunc(b.args, func(a *node) bool { return a.partial }):
		// The body has a frame of its own, so it needs nothing that is around the name. But
		// if an argument might fail, it has to be evaluated.
		return m.branches(out, &Branch{slots: n.def.slots, body: n.def.body, path: b.path})
	case n.kind == kLet:
		s := n.local.slot
		return m.branches(out, into(n.body, func(_ *Worker, f frame) { f[s] = nil }))
	case n.kind == kInline:
		return m.branches(out, into(n.body, m.setup(n), n.args...))
	case n.kind == kOp && n.op == "actionAny":
		for i, a := range n.args {
			path := map[*node]int{n: i}
			maps.Copy(path, b.path)
			out = m.branches(out, &Branch{slots: b.slots, setup: b.setup, args: b.args, body: a, path: path})
		}
		return out
	}
	// What a variable keeps is part of the next state, so the branch depends on it. The
	// values of the slots that setup sets come from the arguments, or from definitions that
	// count where they are used.
	reads := n.reads.union(n.copies)
	for _, a := range b.args {
		reads = reads.union(a.reads)
	}
	b.Reads = slices.Collect(reads.all())
	return append(out, b)
}
