package eval

import (
	"github.com/ymmt2005/goint/internal/value"
)

// truth returns the value of a condition. Anything but a Boolean is a mistake: if it
// counted as false, a step would silently be impossible.
func truth(v value.Value) bool {
	b, ok := v.(value.Bool)
	if !ok {
		value.Fail("QNT501", "A condition must be a Boolean")
	}
	return bool(b)
}

// compile sets the closures of a node and of everything in it.
func (m *Model) compile(n *node) {
	if n.expr != nil {
		return
	}
	for _, a := range n.args {
		m.compile(a)
	}
	switch n.kind {
	case kLambda:
		m.compile(n.fn.body)
	case kLet:
		m.compile(n.local.body)
		m.compile(n.body)
	case kLocal:
		// After inline, no let has the definition.
		m.compile(n.local.body)
	case kNondet, kInline, kCall:
		m.compile(n.body)
	}
	n.expr = m.watch(n, m.expr(n))
	if n.kind != kLit && n.kind != kLambda && n.kind != kDef && n.closed() {
		c, e := &cell{}, n.expr
		n.expr = func(w *Worker, f frame) value.Value { return c.get(w, f, e) }
	}
	if n.action {
		n.act = m.watchAct(n, m.act(n))
		return
	}
	n.act = m.guard(n)
}

func (m *Model) expr(n *node) expr {
	switch n.kind {
	case kLit:
		v := n.lit
		return func(*Worker, frame) value.Value { return v }
	case kSlot:
		s := n.slot
		return func(_ *Worker, f frame) value.Value { return f[s] }
	case kVar:
		i := n.slot
		return func(w *Worker, _ frame) value.Value {
			if w.cur == nil {
				value.Fail("QNT502", "Variable %s not set", w.m.Vars[i])
			}
			w.read[i] = true
			w.touches++
			return w.cur[i]
		}
	case kLambda:
		l := n.fn
		return func(_ *Worker, f frame) value.Value { return &operator{lambda: l, frame: f} }
	case kLocal:
		l := n.local
		if len(l.params) > 0 {
			return func(_ *Worker, f frame) value.Value { return &operator{lambda: l.lambda, frame: f} }
		}
		return func(w *Worker, f frame) value.Value {
			v := f[l.slot]
			if v == nil {
				v = l.body.expr(w, f)
				f[l.slot] = v
			}
			return v
		}
	case kDef:
		return m.defValue(n.def)
	case kLet:
		s, body := n.local.slot, n.body.expr
		return func(w *Worker, f frame) value.Value {
			f[s] = nil
			return body(w, f)
		}
	case kNondet:
		return choice(n)
	case kInline:
		set, body := m.setup(n), n.body.expr
		return func(w *Worker, f frame) value.Value {
			set(w, f)
			return body(w, f)
		}
	case kCall:
		return m.call(n)
	}
	return operators[n.op].compile(n.args)
}

// choice compiles a nondet in a condition. As in TLC, it is true if the condition is true
// for some element. Like exists, it fails if the condition fails for any of them.
func choice(n *node) expr {
	s, set, body, early := n.slot, n.args[0].expr, n.body.expr, !n.body.partial
	return func(w *Worker, f frame) value.Value {
		found := false
		for v := range set(w, f).(value.Set).All() {
			w.poll()
			f[s] = v
			hit, ok := body(w, f).(value.Bool)
			if !ok {
				value.Fail("QNT501", "A nondet outside of an action must give a Boolean")
			}
			if found = found || bool(hit); found && early {
				break
			}
		}
		return value.Bool(found)
	}
}

// setup returns what comes before the body of an inline: it evaluates the arguments.
func (m *Model) setup(n *node) func(w *Worker, f frame) {
	args := m.arguments(n)
	return func(w *Worker, f frame) {
		for i, a := range args {
			f[n.params[i]] = a(w, f)
		}
	}
}

func (m *Model) defValue(d *def) expr {
	if len(d.params) > 0 {
		o := &operator{lambda: d.lambda, slots: d.slots}
		return func(*Worker, frame) value.Value { return o }
	}
	run := func(w *Worker, _ frame) value.Value {
		sp := w.sp
		v := d.body.expr(w, w.push(d.slots))
		w.sp = sp
		return v
	}
	if d.body.reads.empty() {
		return func(w *Worker, f frame) value.Value { return d.cell.get(w, f, run) }
	}
	return func(w *Worker, f frame) value.Value {
		if w.valsAt[d.index] == w.at {
			return w.vals[d.index]
		}
		v := value.Settle(keep(run(w, f)))
		w.vals[d.index], w.valsAt[d.index] = v, w.at
		return v
	}
}

func (m *Model) call(n *node) expr {
	args := m.arguments(n)
	callee := n.body
	if callee.kind == kDef && len(callee.def.params) > 0 {
		d := callee.def
		if d.body.weight >= memoWeight && d.body.reads.empty() && !d.body.action {
			return memoized(d, args)
		}
		return func(w *Worker, f frame) value.Value {
			sp := w.sp
			g := w.push(d.slots)
			for i, a := range args {
				g[d.params[i]] = a(w, f)
			}
			v := d.body.expr(w, g)
			w.sp = sp
			return v
		}
	}
	if callee.kind == kLocal && len(callee.local.params) > 0 {
		l := callee.local
		return func(w *Worker, f frame) value.Value {
			setAll(w, f, f, l.params, args)
			return l.body.expr(w, f)
		}
	}
	get := callee.expr
	return func(w *Worker, f frame) value.Value {
		o := get(w, f).(*operator)
		sp := w.sp
		g := o.enter(w)
		setAll(w, f, g, o.params, args)
		v := o.body.expr(w, g)
		w.sp = sp
		return v
	}
}

// setAll evaluates the arguments in f, and only then sets the parameters in g, since an
// argument may use the same slots.
func setAll(w *Worker, f, g frame, params []int, args []expr) {
	if len(args) == 1 {
		g[params[0]] = args[0](w, f)
		return
	}
	var few [4]value.Value
	vals := few[:0]
	for _, a := range args {
		vals = append(vals, a(w, f))
	}
	for i, v := range vals {
		g[params[i]] = v
	}
}

func (m *Model) act(n *node) action {
	switch n.kind {
	case kLocal:
		if l := n.local; len(l.params) == 0 {
			return entered(l.body.act)
		}
	case kDef:
		if d := n.def; len(d.params) == 0 {
			return func(w *Worker, _ frame, k func()) {
				sp := w.sp
				d.body.act(w, w.push(d.slots), k)
				w.sp = sp
			}
		}
	case kLet:
		s, body := n.local.slot, n.body.act
		return func(w *Worker, f frame, k func()) {
			f[s] = nil
			body(w, f, k)
		}
	case kNondet:
		s, set, body := n.slot, n.args[0].expr, m.watchPick(n)
		return func(w *Worker, f frame, k func()) {
			for v := range set(w, f).(value.Set).All() {
				w.poll()
				f[s] = v
				body(w, f, k)
			}
		}
	case kInline:
		if n.again {
			return entered(n.body.act)
		}
		set, body := m.setup(n), n.body.act
		return func(w *Worker, f frame, k func()) {
			set(w, f)
			body(w, f, k)
		}
	case kCall:
		return m.callAct(n)
	case kOp:
		switch n.op {
		case "assign":
			return assign(n)
		case "actionAll":
			return m.all(n.args)
		case "actionAny":
			return m.watchAny(n, func(w *Worker, f frame, k func()) {
				for _, a := range n.args {
					a.act(w, f, k)
				}
			})
		case "ite":
			cond, then, other := n.args[0].expr, n.args[1].act, n.args[2].act
			return func(w *Worker, f frame, k func()) {
				if truth(cond(w, f)) {
					then(w, f, k)
				} else {
					other(w, f, k)
				}
			}
		case "matchVariant":
			cases := newCases(n.args)
			return func(w *Worker, f frame, k func()) {
				cases.choose(w, f).act(w, f, k)
			}
		}
	}
	// The parts only might be actions, such as a call of a parameter that turns out to be
	// a plain condition. If one does assign to a variable, that fails.
	return m.guard(n)
}

func (m *Model) guard(n *node) action {
	e := m.condition(n)
	return func(w *Worker, f frame, k func()) {
		if truth(e(w, f)) {
			k()
		}
	}
}

// entered runs an action in a copy of the frame, for the same reason as callAct.
func entered(body action) action {
	return func(w *Worker, f frame, k func()) {
		sp := w.sp
		body(w, w.enter(f), k)
		w.sp = sp
	}
}

// callAct compiles a call of an operator that is an action. Such a call always needs a
// frame of its own: the continuation runs before the call is over, and it may contain the
// same call.
func (m *Model) callAct(n *node) action {
	args := m.arguments(n)
	callee := n.body
	if callee.kind == kDef && len(callee.def.params) > 0 {
		d := callee.def
		return func(w *Worker, f frame, k func()) {
			sp := w.sp
			g := w.push(d.slots)
			for i, a := range args {
				g[d.params[i]] = a(w, f)
			}
			d.body.act(w, g, k)
			w.sp = sp
		}
	}
	if callee.kind == kLocal && len(callee.local.params) > 0 {
		l := callee.local
		return func(w *Worker, f frame, k func()) {
			sp := w.sp
			g := w.enter(f)
			setAll(w, f, g, l.params, args)
			l.body.act(w, g, k)
			w.sp = sp
		}
	}
	get := callee.expr
	return func(w *Worker, f frame, k func()) {
		o := get(w, f).(*operator)
		sp := w.sp
		g := o.enter(w)
		setAll(w, f, g, o.params, args)
		o.body.act(w, g, k)
		w.sp = sp
	}
}

func assign(n *node) action {
	if n.args[0].kind != kVar {
		// This is the body of an operator that assigns to its parameter. The resolver has
		// expanded the calls, so nothing should run it.
		return func(*Worker, frame, func()) {
			value.Fail("QNT501", "The left side of an assignment must be a variable. goint cannot tell which one the parameter stands for")
		}
	}
	i, e := n.args[0].slot, n.args[1].expr
	return func(w *Worker, f frame, k func()) {
		if w.next[i] != nil {
			value.Fail("QNT502", "Variable %s is assigned twice in one step", w.m.Vars[i])
		}
		w.next[i] = value.Normal(e(w, f))
		k()
		w.next[i] = nil
	}
}

// all chains actions. Each one runs in the continuation of the one before.
func (m *Model) all(parts []*node) action {
	if len(parts) == 0 {
		return func(_ *Worker, _ frame, k func()) { k() }
	}
	first := parts[0]
	if len(parts) == 1 {
		return first.act
	}
	rest := m.all(parts[1:])
	if !first.action {
		// A guard needs no continuation, which would cost an allocation.
		e := m.condition(first)
		return func(w *Worker, f frame, k func()) {
			if truth(e(w, f)) {
				rest(w, f, k)
			}
		}
	}
	return func(w *Worker, f frame, k func()) {
		first.act(w, f, func() { rest(w, f, k) })
	}
}
