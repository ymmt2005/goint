package exec

import (
	"maps"
	"slices"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

const onlyTests = "it is only for tests, which goint test runs"

// searcher compiles the action of a function for a search. It goes on with what follows the call.
func (c *compiler) searcher(fn *function) *action {
	if fn.search == nil {
		a := c.act(fn, fn.Action, goBack)
		fn.search = &a
	}
	return fn.search
}

// goBack is the end of an action that is called.
func goBack(w *Worker, _ frame) {
	last := len(w.returns) - 1
	b := w.returns[last]
	w.returns = w.returns[:last]
	b.next(w, b.f)
	// The action can have more ways.
	w.returns = append(w.returns, b)
}

// act compiles an action with what follows it. The info is only that of the action.
func (c *compiler) act(fn *function, a core.Action, next step) (out action) {
	switch a := a.(type) {
	case *core.Guard:
		v := c.value(fn, a.Cond)
		out.add(v.info)
		cond := v.run
		if c.m.Explain {
			if a.Refuses != "" {
				out.run = c.refusal(cond, a, next)
				break
			}
			out.run = func(w *Worker, f frame) {
				if w.accepts(cond, f) {
					next(w, f)
				}
			}
			break
		}
		out.run = func(w *Worker, f frame) {
			if truth(cond(w, f)) {
				next(w, f)
			}
		}
	case *core.Answer:
		if !c.m.Explain {
			return c.act(fn, a.In, next)
		}
		is := c.value(fn, a.Is)
		normal := func(w *Worker, f frame) value.Value { return value.Normal(is.run(w, f)) }
		out = c.act(fn, a.In, answered(located(normal, a.Pos), a.Pos, next))
		out.add(is.info)
	case *core.Assign:
		v := c.value(fn, a.Is)
		out.add(v.info)
		i, is := a.Var.Index, v.run
		if c.m.Explain {
			// A set can be too large for a state, although its value was fine.
			is = located(func(w *Worker, f frame) value.Value { return value.Normal(v.run(w, f)) }, a.Pos)
		}
		out.run = func(w *Worker, f frame) {
			if len(w.reasons) > 0 {
				// The code refuses the call, so nothing changes.
				next(w, f)
				return
			}
			if w.next[i] != nil {
				w.failAt(a.Pos, "QNT502", "Variable %s is assigned twice in one step", w.m.Vars[i])
			}
			w.next[i] = value.Normal(is(w, f))
			next(w, f)
			w.next[i] = nil
		}
	case *core.All:
		out.run = next
		for _, p := range slices.Backward(a.Parts) {
			part := c.act(fn, p, out.run)
			out.add(part.info)
			out.run = part.run
		}
	case *core.Any:
		parts := make([]step, len(a.Parts))
		for i, p := range a.Parts {
			part := c.act(fn, p, next)
			out.add(part.info)
			parts[i] = part.run
			if c.m.Explain {
				parts[i] = tried(part.run)
			}
		}
		out.run = func(w *Worker, f frame) {
			if i, ok := w.path[a]; ok {
				parts[i](w, f)
				return
			}
			for _, p := range parts {
				// Several of these one after another can have as many ways as a large set.
				w.poll()
				p(w, f)
			}
		}
	case *core.IfAction:
		cond, then, other := c.value(fn, a.Cond), c.act(fn, a.Then, next), c.act(fn, a.Else, next)
		out.add(cond.info)
		out.add(then.info)
		out.add(other.info)
		out.run = func(w *Worker, f frame) {
			if truth(cond.run(w, f)) {
				then.run(w, f)
			} else {
				other.run(w, f)
			}
		}
		if c.refuses() {
			same := onlyAssigns(a)
			out.run = func(w *Worker, f frame) {
				v := w.known(cond.run, f)
				if isUnknown(v) && same {
					next(w, f)
					return
				}
				if isUnknown(v) || truth(v) {
					w.poll()
					then.run(w, f)
				}
				if isUnknown(v) || !truth(v) {
					w.poll()
					other.run(w, f)
				}
			}
		}
	case *core.MatchAction:
		of := c.value(fn, a.Of)
		out.add(of.info)
		var cs cases[step]
		for _, x := range a.Cases {
			l := fn.local(x.Local)
			body := c.act(fn, x.Body, next)
			out.add(body.info)
			out.bound(l)
			cs = append(cs, match[step]{x.Tag, l.slot, body.run})
		}
		out.run = func(w *Worker, f frame) { cs.choose(of.run(w, f), f)(w, f) }
		if c.refuses() {
			same := onlyAssigns(a)
			out.run = func(w *Worker, f frame) {
				v := w.known(of.run, f)
				if !isUnknown(v) {
					cs.choose(v, f)(w, f)
					return
				}
				if same {
					next(w, f)
					return
				}
				for _, x := range cs {
					w.poll()
					f[x.slot] = v
					x.body(w, f)
				}
			}
		}
	case *core.LetAction:
		set, is := c.let(fn, a.Local, a.Is, a.When, true)
		body := c.act(fn, a.In, next)
		out.add(body.info)
		out.bound(fn.local(a.Local))
		out.add(is)
		out.run = func(w *Worker, f frame) {
			set(w, f)
			body.run(w, f)
		}
	case *core.Pick:
		of, l := c.value(fn, a.Of), fn.local(a.Local)
		body := c.act(fn, a.In, next)
		out.add(body.info)
		out.bound(l)
		out.add(of.info)
		s, set, in := l.slot, of.run, body.run
		if c.m.Explain {
			in = watchPick(a, s, in)
			// The set itself was fine, but it can have too many elements. If so, there is not even a first one. The loop below is no part of this, since the rest of the step runs in it.
			set = located(func(w *Worker, f frame) value.Value {
				all := of.run(w, f)
				for range all.(value.Set).All() {
					break
				}
				return all
			}, a.Pos)
		}
		out.run = func(w *Worker, f frame) {
			of := set(w, f).(value.Set)
			if finite, ok := of.(*value.FiniteSet); ok {
				// This is the same without an iterator, which would need memory each time.
				for _, v := range finite.Elems() {
					w.poll()
					f[s] = v
					in(w, f)
				}
				return
			}
			for v := range of.All() {
				w.poll()
				f[s] = v
				in(w, f)
			}
		}
		if c.refuses() {
			all := out.run
			out.run = func(w *Worker, f frame) {
				if len(w.reasons) > 0 {
					if v := w.known(set, f); isUnknown(v) || value.IsEmpty(v.(value.Set)) {
						f[s] = unknown{}
						in(w, f)
						return
					}
				}
				all(w, f)
			}
		}
	case *core.Do:
		out = c.do(fn, a, next)
	case *core.NamedAction:
		if !c.m.Explain {
			return c.act(fn, a.In, next)
		}
		out = c.act(fn, a.In, noted(note{kind: noteEnd}, next))
		out.run = started(&a.Written, c.arguments(fn, &a.Written), out.run)
	case *core.UsedArgument:
		if !c.m.Explain {
			return c.act(fn, a.In, next)
		}
		out = c.act(fn, a.In, noted(note{kind: noteArgumentEnd}, next))
		out.run = noted(note{kind: noteArgument, of: a.Of}, out.run)
	default:
		c.fail(positionOf(a), "%s is not supported here: %s", nameOf(a), onlyTests)
		out.run = next
	}
	return out
}

// onlyAssigns reports whether all ways through an action are the same where nothing changes. Then one is enough. Many of these one after another would have far too many.
func onlyAssigns(a core.Action) bool {
	switch a := a.(type) {
	case *core.Assign:
		return true
	case *core.All:
		return !slices.ContainsFunc(a.Parts, func(p core.Action) bool { return !onlyAssigns(p) })
	case *core.IfAction:
		return onlyAssigns(a.Then) && onlyAssigns(a.Else)
	case *core.MatchAction:
		return !slices.ContainsFunc(a.Cases, func(x core.Case[core.Action]) bool { return !onlyAssigns(x.Body) })
	case *core.LetAction:
		return onlyAssigns(a.In)
	}
	return false
}

func (c *compiler) do(fn *function, a *core.Do, next step) (out action) {
	d := c.function(a.Func)
	args := c.values(fn, a.Args, &out.info)
	in := c.searcher(d)
	out.add(info{reads: in.reads, partial: true, weight: in.weight})
	body, params := in.run, d.params
	if c.m.Explain {
		next = noted(note{kind: noteEnd}, next)
	}
	enter := func(w *Worker, f, g frame) {
		for i, a := range args {
			g[params[i]] = a(w, f)
		}
	}
	if c.m.Explain {
		enter = entered(d, a, args)
	}
	out.run = func(w *Worker, f frame) {
		sp, notes := w.sp, len(w.notes)
		g := w.push(d.slots)
		enter(w, f, g)
		w.returns = append(w.returns, back{next, f})
		body(w, g)
		w.returns = w.returns[:len(w.returns)-1]
		w.sp, w.notes = sp, w.notes[:notes]
	}
	return out
}

func positionOf(a core.Action) syntax.Pos {
	switch a := a.(type) {
	case *core.Then:
		return a.Pos
	case *core.Reps:
		return a.Pos
	case *core.Expect:
		return a.Pos
	case *core.Fail:
		return a.Pos
	}
	return syntax.Pos{}
}

func nameOf(a core.Action) string {
	switch a.(type) {
	case *core.Then:
		return "then"
	case *core.Reps:
		return "reps"
	case *core.Expect:
		return "expect"
	}
	return "fail"
}

// Branch is one way to take an action. An action is an any{} of its branches.
type Branch struct {
	slots int
	// setup gives the frame that the body needs, from the one before.
	setup []func(w *Worker, f frame) frame
	body  step

	// Reads are the places of the variables in a state that the branch depends on. They are in ascending order. The next states are the same for two states with the same values of these.
	Reads []int
	// path says which part of each any{} around the branch leads to it.
	path map[*core.Any]int
}

// maxBranches is how many branches an action can have. The last one takes all other ways.
const maxBranches = 4096

// splitter makes the branches of an action.
type splitter struct {
	c   *compiler
	out []*Branch
}

// place is where a splitter is.
type place struct {
	fn    *function
	setup []func(w *Worker, f frame) frame
	reads bits
	path  map[*core.Any]int
}

func (p place) then(reads bits, set func(w *Worker, f frame) frame) place {
	p.setup, p.reads = append(slices.Clip(p.setup), set), p.reads.union(reads)
	return p
}

// Branches returns the branches of a condition that is an action, in the order in which the action tries them.
func (m *Model) Branches(condition int) []*Branch {
	fn := m.conditions[condition]
	s := &splitter{c: m.compiler}
	s.split(fn.slots, fn.Action, place{fn: fn})
	return s.out
}

// split adds the branches of an action after which nothing follows.
func (s *splitter) split(slots int, a core.Action, p place) {
	if s.c.has(Split) && len(s.out) < maxBranches {
		switch a := a.(type) {
		case *core.NamedAction:
			s.split(slots, a.In, p)
			return
		case *core.UsedArgument:
			s.split(slots, a.In, p)
			return
		case *core.Answer:
			if s.c.m.Explain {
				// A search does not need it, but whoever wants to know what the steps depend on.
				p.reads = p.reads.union(s.c.value(p.fn, a.Is).reads)
			}
			s.split(slots, a.In, p)
			return
		case *core.LetAction:
			set, is := s.c.let(p.fn, a.Local, a.Is, a.When, true)
			s.split(slots, a.In, p.then(is.reads, func(w *Worker, f frame) frame {
				set(w, f)
				return f
			}))
			return
		case *core.Do:
			d := s.c.function(a.Func)
			s.c.searcher(d)
			var does info
			args := s.c.values(p.fn, a.Args, &does)
			q := p.then(does.reads, func(w *Worker, f frame) frame {
				g := w.push(d.slots)
				for i, a := range args {
					g[d.params[i]] = a(w, f)
				}
				return g
			})
			q.fn = d
			s.split(slots, a.Func.Action, q)
			return
		case *core.Any:
			if len(a.Parts) == 0 {
				break
			}
			for i, part := range a.Parts {
				q := p
				q.path = map[*core.Any]int{a: i}
				maps.Copy(q.path, p.path)
				s.split(slots, part, q)
			}
			return
		}
	}
	body := s.c.act(p.fn, a, arrive)
	s.out = append(s.out, &Branch{slots: slots, setup: p.setup, body: body.run, Reads: slices.Collect(p.reads.union(body.reads).all()), path: p.path})
}

// arrive is the end of a step.
func arrive(w *Worker, _ frame) {
	if err := w.missing(); err != nil {
		panic(err)
	}
	w.yield(w.next)
}

// Next calls yield for each state that the branch of an action allows after s. It may do so more than once for the same state. s is nil for an initial action. yield must copy
// its argument to keep it, and must not use the worker. It can panic with ErrFound to end the branch.
func (w *Worker) Next(b *Branch, s State, yield func(State)) error {
	w.yield = yield
	err := w.in(s, func() {
		f := w.push(b.slots)
		for _, set := range b.setup {
			f = set(w, f)
		}
		b.body(w, f)
	})
	// The search skips a state if the branch ran on one with the same values of b.Reads. If this run read nothing else, that is right, whatever the analysis does.
	for i, read := range w.read {
		if read && !slices.Contains(b.Reads, i) {
			panic("goint: a branch reads " + w.m.Vars[i] + ", which its analysis did not find")
		}
	}
	return err
}
