package exec

import (
	"slices"

	"github.com/ymmt2005/goint/internal/builtin"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// unsupported are operators of Quint that no evaluator of goint has, with the reason.
var unsupported = map[string]string{
	"allLists":           "the set of all lists is infinite. Use allListsUpTo",
	"apalache::generate": "it is only for Apalache",
}

// total has the operators that never fail on arguments of the right types. There are three exceptions: a set can have too many elements to put it into another value, an operator can
// need the elements of Int or Nat, also in an exists or a forall, and an integer can be too large for the memory. If a quantifier stops before such a mistake, its result is still right,
// and it is that of TLC. To tell these would mean that conditions such as m.in(S.setOfMaps(Int)) never stop early.
var total = map[string]bool{
	"eq": true, "neq": true, "not": true, "iff": true, "iadd": true, "isub": true, "imul": true, "iuminus": true, "ilt": true, "ilte": true, "igt": true, "igte": true,
	"Tup": true, "item": true, "variant": true, "fieldNames": true, "Set": true, "in": true, "contains": true, "keys": true, "put": true,
	"List": true, "length": true, "append": true, "concat": true, "indices": true,
}

// value compiles a value.
func (c *compiler) value(fn *function, v core.Value) code {
	out, pos := c.plain(fn, v)
	if c.m.Explain && pos.File != nil {
		out.run = located(out.run, pos)
	}
	if !out.constant && !out.says && c.has(Constants) && out.reads.empty() && out.free.empty() {
		l, run := &cell{}, out.run
		out.run = func(w *Worker, f frame) value.Value { return l.get(w, f, run) }
		out.constant = true
	}
	return out
}

func (c *compiler) values(fn *function, vs []core.Value, in *info) []expr {
	out := make([]expr, len(vs))
	for i, v := range vs {
		x := c.value(fn, v)
		in.add(x.info)
		out[i] = x.run
	}
	return out
}

// bound removes the slot of a local from those that an expression needs.
func (i *info) bound(l *local) { i.free = i.free.without(l.slot) }

func (c *compiler) plain(fn *function, v core.Value) (out code, pos syntax.Pos) {
	out.weight = 1
	switch v := v.(type) {
	case *core.Lit:
		is := v.Is
		out.run, out.constant = func(*Worker, frame) value.Value { return is }, true
	case *core.Read:
		i := v.Var.Index
		out.reads = out.reads.with(i)
		// This can fail, although it is not partial. What must not fail asks for sets.
		out.run = func(w *Worker, _ frame) value.Value {
			if w.cur == nil || w.cur[i] == nil {
				value.Fail("QNT502", "Variable %s not set", w.m.Vars[i])
			}
			w.read[i] = true
			w.touches++
			return w.cur[i]
		}
		return out, v.Pos
	case *core.Get:
		out = c.get(fn.local(v.Local))
	case *core.Let:
		set, is := c.let(fn, v.Local, v.Is, v.When, false)
		body := c.value(fn, v.In)
		out.info.add(body.info)
		out.bound(fn.local(v.Local))
		out.add(is)
		in := body.run
		out.run = func(w *Worker, f frame) value.Value {
			set(w, f)
			return in(w, f)
		}
	case *core.Call:
		return c.call(fn, v), v.Pos
	case *core.Op:
		return c.op(fn, v), v.Pos
	case *core.Over:
		return c.over(fn, v), v.Pos
	case *core.Logic:
		out.run = c.logic(fn, v, &out.info)
	case *core.If:
		args := c.values(fn, []core.Value{v.Cond, v.Then, v.Else}, &out.info)
		cond, then, other := args[0], args[1], args[2]
		out.run = func(w *Worker, f frame) value.Value {
			if truth(cond(w, f)) {
				return then(w, f)
			}
			return other(w, f)
		}
	case *core.Match:
		of := c.value(fn, v.Of)
		out.add(of.info)
		var cs cases[expr]
		for _, x := range v.Cases {
			body, l := c.value(fn, x.Body), fn.local(x.Local)
			out.add(body.info)
			out.bound(l)
			cs = append(cs, match[expr]{x.Tag, l.slot, body.run})
		}
		out.run = func(w *Worker, f frame) value.Value { return cs.choose(of.run(w, f), f)(w, f) }
		return out, v.Pos
	case *core.Record:
		out.run = record(v.Names, c.values(fn, v.Args, &out.info))
		return out, v.Pos
	case *core.Field:
		of, name := c.value(fn, v.Of), v.Name
		out.add(of.info)
		out.run = func(w *Worker, f frame) value.Value { return of.run(w, f).(*value.Record).Field(name) }
	case *core.With:
		out.run = c.with(fn, v, &out.info)
		return out, v.Pos
	case *core.Named:
		out = c.value(fn, v.In)
		if c.m.Explain {
			out.run = c.watchNamed(fn, &v.Written, out.run)
		}
	case *core.Next:
		out = c.next(fn, v)
	case *core.Enabled:
		return c.enabled(fn, v), v.Pos
	default:
		panic("goint: unknown value")
	}
	return out, pos
}

// get compiles the use of a local.
func (c *compiler) get(l *local) (out code) {
	s := l.slot
	out.weight = 1
	out.free = out.free.with(s)
	if l.is == nil {
		out.run = func(_ *Worker, f frame) value.Value { return f[s] }
		if c.refuses() {
			out.partial = true
			out.run = func(_ *Worker, f frame) value.Value {
				if isUnknown(f[s]) {
					value.Fail("goint", "this has no value, and the code must refuse the call before it needs one")
				}
				return f[s]
			}
		}
		return out
	}
	is := l.is.run
	out.add(l.is.info)
	// The state in which it is evaluated can lack a variable that the current one has.
	out.partial = out.partial || l.kept
	if !l.kept {
		out.run = func(w *Worker, f frame) value.Value {
			v := f[s]
			if v == nil {
				v = is(w, f)
				f[s] = v
			}
			return v
		}
		return out
	}
	out.run = func(w *Worker, f frame) value.Value {
		k, ok := f[s].(*kept)
		if !ok {
			return f[s]
		}
		cur, at := w.cur, w.at
		w.cur, w.at = k.cur, k.at
		v := is(w, f)
		w.cur, w.at = cur, at
		f[s] = v
		return v
	}
	return out
}

// let compiles the definition of a local, and returns what comes before its uses, with what that does. In an action, the value can be unknown.
func (c *compiler) let(fn *function, l *core.Local, is core.Value, when core.When, action bool) (set step, does info) {
	at, v := fn.local(l), c.value(fn, is)
	s := at.slot
	switch when {
	case core.Now:
		if action && c.refuses() {
			return func(w *Worker, f frame) { f[s] = w.known(v.run, f) }, v.info
		}
		return func(w *Worker, f frame) { f[s] = v.run(w, f) }, v.info
	case core.Needed:
		at.is = &v
		return func(_ *Worker, f frame) { f[s] = nil }, info{}
	}
	at.is, at.kept = &v, true
	return func(w *Worker, f frame) { f[s] = &kept{w.cur, w.at} }, info{}
}

func (c *compiler) call(fn *function, v *core.Call) (out code) {
	d := c.function(v.Func)
	out.weight = 1
	args := c.values(fn, v.Args, &out.info)
	body := d.value
	out.add(info{reads: body.reads, partial: body.partial, steps: body.steps, weight: body.weight})
	pure := body.reads.empty()
	switch {
	case len(args) == 0 && pure && c.has(Constants):
		run := func(w *Worker, _ frame) value.Value { return enter(w, d) }
		out.run = func(w *Worker, f frame) value.Value { return d.cell.get(w, f, run) }
		out.constant = !c.m.Explain
	case len(args) == 0 && !pure && !body.steps && c.has(States):
		out.run = func(w *Worker, _ frame) value.Value {
			if w.valsAt[d.index] == w.at {
				return w.vals[d.index]
			}
			v := w.m.settle(enter(w, d))
			w.vals[d.index], w.valsAt[d.index] = v, w.at
			return v
		}
	case len(args) == 0:
		out.run = func(w *Worker, _ frame) value.Value { return enter(w, d) }
	case pure && body.weight >= memoWeight && c.has(Memos) && !(c.m.Explain && c.m.Debugs):
		// A message must not get lost. If the body has one, however deep, the model knows by now.
		out.run = memoized(d, args, c.m.Explain)
	case c.m.Explain:
		out.run = c.watchArguments(d, args)
	default:
		out.run = func(w *Worker, f frame) value.Value {
			sp := w.sp
			g := w.push(d.slots)
			for i, a := range args {
				g[d.params[i]] = a(w, f)
			}
			v := d.value.run(w, g)
			w.sp = sp
			return v
		}
	}
	if c.m.Explain {
		out.run = watched(v.Func.Name, v.Pos, out.run)
	}
	return out
}

// enter evaluates a function without parameters.
func enter(w *Worker, d *function) value.Value {
	sp := w.sp
	v := d.value.run(w, w.push(d.slots))
	w.sp = sp
	return v
}

func (c *compiler) op(fn *function, v *core.Op) (out code) {
	out.weight = 1
	if why := unsupported[v.Name]; why != "" {
		// An argument of enabled can be an action, which has no value.
		c.fail(v.Pos, "the operator %s is not supported: %s", v.Name, why)
		return out
	}
	args := c.values(fn, v.Args, &out.info)
	out.partial = out.partial || !total[v.Name]
	if v.Name == "q::debug" {
		msg, x := args[0], args[1]
		out.says = c.m.Explain
		c.m.Debugs = true
		out.run = func(w *Worker, fr frame) value.Value {
			m := msg(w, fr)
			v := x(w, fr)
			w.say(m.(*value.Str).Text(), v)
			return v
		}
	} else if f := builtin.One[v.Name]; f != nil {
		x := args[0]
		out.run = func(w *Worker, fr frame) value.Value { return f(x(w, fr)) }
	} else if f := builtin.Two[v.Name]; f != nil {
		x, y := args[0], args[1]
		out.run = func(w *Worker, fr frame) value.Value {
			a := x(w, fr)
			return f(a, y(w, fr))
		}
	} else if f := builtin.Three[v.Name]; f != nil {
		x, y, z := args[0], args[1], args[2]
		out.run = func(w *Worker, fr frame) value.Value {
			a := x(w, fr)
			b := y(w, fr)
			return f(a, b, z(w, fr))
		}
	} else if f := builtin.Many[v.Name]; f != nil {
		out.run = func(w *Worker, fr frame) value.Value {
			vs := make([]value.Value, len(args))
			for i, a := range args {
				vs[i] = a(w, fr)
			}
			return f(vs)
		}
	} else {
		if v.Name != "never" {
			c.fail(v.Pos, "the operator %s is not supported: goint does not know it", v.Name)
		}
		out.constant = true
		out.run = func(*Worker, frame) value.Value {
			value.Fail("QNT501", "An operator from inside a value cannot be called")
			return nil
		}
	}
	return out
}

func (c *compiler) over(fn *function, v *core.Over) (out code) {
	args := c.values(fn, v.Args, &out.info)
	body := c.value(fn, v.Func.Body)
	in := body.info
	params := make([]int, len(v.Func.Params))
	for i, p := range v.Func.Params {
		l := fn.local(p)
		params[i] = l.slot
		in.bound(l)
	}
	out.add(in)
	// This is a loop.
	out.weight = min(8*(out.weight+1), maxWeight)
	run := body.run
	if v.Name == "exists" || v.Name == "forall" {
		// A mistake in the condition for any element is a mistake of the whole, as in the TypeScript evaluator of Quint. The Rust one and TLC stop at the first hit, so whether
		// they fail depends on the order of the set. So this stops early only if the condition cannot fail. The comment at total has the exceptions.
		hit, total := v.Name == "exists", !body.partial && c.has(Early)
		set, p, reads := args[0], params[0], slices.Collect(body.reads.all())
		out.run = func(w *Worker, f frame) value.Value {
			found, early := false, total && w.sets(reads)
			of := set(w, f).(value.Set)
			if finite, ok := of.(*value.FiniteSet); ok {
				// This is the same without an iterator, which would need memory each time.
				for _, e := range finite.Elems() {
					w.poll()
					f[p] = e
					if truth(run(w, f)) == hit {
						found = true
						if early {
							break
						}
					}
				}
				return value.Bool(found == hit)
			}
			for e := range of.All() {
				w.poll()
				f[p] = e
				if truth(run(w, f)) == hit {
					found = true
					if early {
						break
					}
				}
			}
			return value.Bool(found == hit)
		}
		return out
	}
	out.partial = true
	call := func(w *Worker, f frame) builtin.Call {
		c := w.callback()
		c.f, c.run, c.params = f, run, params
		return c.call
	}
	if op := builtin.Over[v.Name]; op != nil {
		x := args[0]
		out.run = func(w *Worker, f frame) value.Value {
			v := op(x(w, f), call(w, f))
			w.active--
			return v
		}
		return out
	}
	op, x, y := builtin.OverTwo[v.Name], args[0], args[1]
	out.run = func(w *Worker, f frame) value.Value {
		a := x(w, f)
		b := y(w, f)
		v := op(a, b, call(w, f))
		w.active--
		return v
	}
	return out
}

// callback is an operator that is an argument of a builtin one, which calls it for each element. A worker uses them again and
// again, since a new function each time would need memory.
type callback struct {
	f      frame
	run    expr
	params []int
	call   builtin.Call
}

// callback returns one that no operator in progress uses. The caller counts w.active down when the operator is done.
func (w *Worker) callback() *callback {
	if w.active == len(w.callbacks) {
		c := &callback{}
		c.call = func(a, b value.Value) value.Value {
			w.poll()
			c.f[c.params[0]] = a
			if len(c.params) > 1 {
				c.f[c.params[1]] = b
			}
			return c.run(w, c.f)
		}
		w.callbacks = append(w.callbacks, c)
	}
	w.active++
	return w.callbacks[w.active-1]
}

func (c *compiler) logic(fn *function, v *core.Logic, in *info) expr {
	args := c.values(fn, v.Args, in)
	if v.Name == "implies" {
		x, y := args[0], args[1]
		return func(w *Worker, f frame) value.Value { return value.Bool(!truth(x(w, f)) || truth(y(w, f))) }
	}
	stop := v.Name == "or"
	return func(w *Worker, f frame) value.Value {
		for _, a := range args {
			if truth(a(w, f)) == stop {
				return value.Bool(stop)
			}
		}
		return value.Bool(!stop)
	}
}

// match is a case of a match.
type match[T any] struct {
	tag  string
	slot int
	body T
}

type cases[T any] []match[T]

// choose sets the parameter of the case that fits, and returns its body.
func (cs cases[T]) choose(of value.Value, f frame) (none T) {
	v := of.(*value.Variant)
	for i := range cs {
		c := &cs[i]
		if c.tag != "_" && c.tag != v.Tag() {
			continue
		}
		f[c.slot] = v.Value()
		return c.body
	}
	value.Fail("QNT505", "No match for variant %s", v.Tag())
	return none
}

func record(names []string, args []expr) expr {
	shape := value.ShapeOf(names...)
	at := make([]int, len(names))
	for i, n := range names {
		at[i] = shape.Index(n)
	}
	return func(w *Worker, f frame) value.Value {
		vals := make([]value.Value, len(shape.Names()))
		for i, j := range at {
			vals[j] = args[i](w, f)
		}
		return value.NewRecord(shape, vals)
	}
}

// with sets several fields at once, since { ...r, a: 1, b: 2 } is with(with(r, a, 1), b, 2).
func (c *compiler) with(fn *function, v *core.With, in *info) expr {
	var names []string
	var is []core.Value
	of := core.Value(v)
	for v, ok := of.(*core.With); ok; v, ok = of.(*core.With) {
		names, is, of = append(names, v.Name), append(is, v.Is), v.Of
	}
	// The outermost one is the last to count.
	slices.Reverse(names)
	slices.Reverse(is)
	r := c.value(fn, of)
	in.add(r.info)
	args := c.values(fn, is, in)
	return func(w *Worker, f frame) value.Value {
		old := r.run(w, f).(*value.Record)
		vs := make([]value.Value, len(args))
		for i, a := range args {
			vs[i] = a(w, f)
		}
		return old.With(names, vs)
	}
}
