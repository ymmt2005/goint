package eval

import (
	"errors"
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/value"
)

// builtin is a built-in operator.
type builtin struct {
	// args is the number of arguments, or -1 for any.
	args    int
	compile func(args []*node) expr
}

// operators has the built-in operators. The names are those of the IR.
var operators map[string]builtin

// unsupported are operators of Quint that this evaluator does not have, with the reason.
var unsupported = map[string]string{
	"always": temporal, "eventually": temporal, "next": temporal, "orKeep": temporal, "mustChange": temporal,
	"enabled": temporal, "weakFair": temporal, "strongFair": temporal, "leadsTo": temporal,
	"then": runs, "expect": runs, "reps": runs, "fail": runs,
	"allLists":           "the set of all lists is infinite",
	"chooseSome":         "it is not clear yet which element it must give",
	"oneOf":              "it needs a nondet around it",
	"q::debug":           "it is planned",
	"apalache::generate": "it is only for Apalache",
}

const (
	temporal = "temporal properties are not planned yet"
	runs     = "run tests are planned"
)

func checkOperator(name string, args []*node) error {
	o, ok := operators[name]
	switch {
	case unsupported[name] != "":
		return fmt.Errorf("the operator %s is not supported: %s", name, unsupported[name])
	case !ok:
		return fmt.Errorf("unknown operator %s", name)
	case o.args >= 0 && o.args != len(args):
		return fmt.Errorf("%s needs %d arguments, and gets %d", name, o.args, len(args))
	}
	// These need the text of an argument before they run.
	var labels []*node
	switch name {
	case "field", "with":
		labels = args[1:2]
	case "Rec":
		for pair := range slices.Chunk(args, 2) {
			labels = append(labels, pair[0])
		}
	case "matchVariant":
		for c := range slices.Chunk(args[1:], 2) {
			labels = append(labels, c[0])
			if len(c) != 2 || c[1].kind != kLambda || len(c[1].fn.params) != 1 {
				return errors.New("a case of a match must be a lambda with one parameter")
			}
		}
	}
	for _, l := range labels {
		if _, ok := l.lit.(*value.Str); !ok {
			return fmt.Errorf("%s needs a literal as the name of a field or a variant", name)
		}
	}
	return nil
}

func set(v value.Value) value.Set      { return v.(value.Set) }
func list(v value.Value) []value.Value { return v.(*value.List).Elems() }
func text(n *node) string              { return n.lit.(*value.Str).Text() }
func compare(a, b value.Value) int     { return value.CompareInt(a, b) }
func boolean(b bool) value.Value       { return value.Bool(b) }
func not(v value.Value) value.Value    { return value.Bool(!truth(v)) }
func eq(a, b value.Value) value.Value  { return boolean(value.Equal(a, b)) }
func neq(a, b value.Value) value.Value { return boolean(!value.Equal(a, b)) }

func one(f func(a value.Value) value.Value) builtin {
	return builtin{1, func(args []*node) expr {
		x := args[0].expr
		return func(w *Worker, fr frame) value.Value { return f(x(w, fr)) }
	}}
}

func two(f func(a, b value.Value) value.Value) builtin {
	return builtin{2, func(args []*node) expr {
		x, y := args[0].expr, args[1].expr
		return func(w *Worker, fr frame) value.Value {
			a := x(w, fr)
			return f(a, y(w, fr))
		}
	}}
}

func three(f func(a, b, c value.Value) value.Value) builtin {
	return builtin{3, func(args []*node) expr {
		x, y, z := args[0].expr, args[1].expr, args[2].expr
		return func(w *Worker, fr frame) value.Value {
			a := x(w, fr)
			b := y(w, fr)
			return f(a, b, z(w, fr))
		}
	}}
}

func many(f func(vs []value.Value) value.Value) builtin {
	return builtin{-1, func(args []*node) expr {
		return func(w *Worker, fr frame) value.Value {
			vs := make([]value.Value, len(args))
			for i, a := range args {
				vs[i] = a.expr(w, fr)
			}
			return f(vs)
		}
	}}
}

// callback is an argument that is an operator.
type callback struct {
	params []int
	body   expr
	// value gives the operator if it is no lambda.
	value expr
	// call is what an Explainer notes for each call. It is nil for a lambda.
	call *node
}

func newCallback(n *node) callback {
	if n.kind == kLambda {
		return callback{params: n.fn.params, body: n.fn.body.expr}
	}
	if n.kind == kLocal && len(n.local.params) > 0 {
		return callback{params: n.local.params, body: n.local.body.expr, call: callOf(n)}
	}
	return callback{value: n.expr, call: callOf(n)}
}

// ready returns a function that calls the operator. The function is only good until the
// expression around it is done.
func (c callback) ready(w *Worker, f frame) func(args ...value.Value) value.Value {
	run := c.run(w, f)
	if w.m.explain && c.call != nil {
		return w.watchCallback(c.call, run)
	}
	return run
}

func (c callback) run(w *Worker, f frame) func(args ...value.Value) value.Value {
	if c.value == nil {
		return func(args ...value.Value) value.Value {
			w.poll()
			for i, p := range c.params {
				f[p] = args[i]
			}
			return c.body(w, f)
		}
	}
	o := c.value(w, f).(*operator)
	return func(args ...value.Value) value.Value {
		w.poll()
		sp := w.sp
		g := o.enter(w)
		for i, p := range o.params {
			g[p] = args[i]
		}
		v := o.body.expr(w, g)
		w.sp = sp
		return v
	}
}

// over is an operator on a collection with a callback.
func over(f func(v value.Value, call func(...value.Value) value.Value) value.Value) builtin {
	return builtin{2, func(args []*node) expr {
		x, c := args[0].expr, newCallback(args[1])
		return func(w *Worker, fr frame) value.Value {
			v := x(w, fr)
			return f(v, c.ready(w, fr))
		}
	}}
}

// quantifier is exists for hit = true, and forall for hit = false.
//
// An error in the condition for any element is an error of the whole, as in Quint's
// TypeScript evaluator. The Rust one and TLC stop at the first hit, so whether they fail
// depends on the order of the set. So this stops early only if the condition cannot fail.
func quantifier(hit bool) builtin {
	return builtin{2, func(args []*node) expr {
		s, c := args[0].expr, newCallback(args[1])
		early := args[1].kind != kSlot && !args[1].partial
		return func(w *Worker, f frame) value.Value {
			call := c.ready(w, f)
			found := false
			for e := range set(s(w, f)).All() {
				if truth(call(e)) == hit {
					found = true
					if early {
						break
					}
				}
			}
			return value.Bool(found == hit)
		}
	}}
}

// total has the operators that never fail on arguments of the right types. There are two
// exceptions, which do not matter for a quantifier: a set can have too many elements to
// put it into another value, and an integer can be too large for the memory. No operator
// that calls another one is here, since that one may fail.
var total = map[string]bool{
	"eq": true, "neq": true, "not": true, "iff": true, "and": true, "or": true, "implies": true, "ite": true,
	"matchVariant": true, "iadd": true, "isub": true, "imul": true, "iuminus": true,
	"ilt": true, "ilte": true, "igt": true, "igte": true,
	"Tup": true, "item": true, "variant": true, "Rec": true, "with": true, "field": true, "fieldNames": true,
	"Set": true, "in": true, "contains": true, "keys": true, "put": true,
	"List": true, "length": true, "append": true, "concat": true, "indices": true,
}

func fold(elems func(value.Value) []value.Value, fromRight bool) builtin {
	return builtin{3, func(args []*node) expr {
		x, start, c := args[0].expr, args[1].expr, newCallback(args[2])
		return func(w *Worker, fr frame) value.Value {
			vs := elems(x(w, fr))
			acc := start(w, fr)
			call := c.ready(w, fr)
			if fromRight {
				for _, v := range slices.Backward(vs) {
					acc = call(v, acc)
				}
				return acc
			}
			for _, v := range vs {
				acc = call(acc, v)
			}
			return acc
		}
	}}
}

// until is and{} for stop = false, and or{} for stop = true.
func until(stop bool) builtin {
	return builtin{-1, func(args []*node) expr {
		return func(w *Worker, fr frame) value.Value {
			for _, a := range args {
				if truth(a.expr(w, fr)) == stop {
					return value.Bool(stop)
				}
			}
			return value.Bool(!stop)
		}
	}}
}

// match is a case of matchVariant.
type match struct {
	tag  string
	slot int
	body *node
}

type matches struct {
	of    expr
	cases []match
}

func newCases(args []*node) *matches {
	m := &matches{of: args[0].expr}
	for c := range slices.Chunk(args[1:], 2) {
		m.cases = append(m.cases, match{tag: text(c[0]), slot: c[1].fn.params[0], body: c[1].fn.body})
	}
	return m
}

// choose sets the parameter of the case that fits, and returns its body.
func (m *matches) choose(w *Worker, f frame) *node {
	v := m.of(w, f).(*value.Variant)
	for i := range m.cases {
		c := &m.cases[i]
		if c.tag != "_" && c.tag != v.Tag() {
			continue
		}
		f[c.slot] = v.Value()
		return c.body
	}
	value.Fail("QNT505", "No match for variant %s", v.Tag())
	return nil
}

func record(args []*node) expr {
	names := make([]string, 0, len(args)/2)
	for c := range slices.Chunk(args, 2) {
		names = append(names, text(c[0]))
	}
	shape := value.ShapeOf(names...)
	at := make([]int, len(names))
	for i, n := range names {
		at[i] = shape.Index(n)
	}
	return func(w *Worker, f frame) value.Value {
		vals := make([]value.Value, len(shape.Names()))
		for i, j := range at {
			vals[j] = args[2*i+1].expr(w, f)
		}
		return value.NewRecord(shape, vals)
	}
}

// with sets several fields at once, since { ...r, a: 1, b: 2 } is with(with(r, a, 1), b, 2).
func with(args []*node) expr {
	var names []string
	var vals []expr
	of := args[0]
	for args := args; ; args = of.args {
		names = append(names, text(args[1]))
		vals = append(vals, args[2].expr)
		if of = args[0]; of.kind != kOp || of.op != "with" || of.closed() {
			break
		}
	}
	// The outermost one is the last to count.
	slices.Reverse(names)
	slices.Reverse(vals)
	return func(w *Worker, f frame) value.Value {
		r := of.expr(w, f).(*value.Record)
		vs := make([]value.Value, len(vals))
		for i, e := range vals {
			vs[i] = e(w, f)
		}
		return r.With(names, vs)
	}
}

func element(vs []value.Value, at value.Value) value.Value {
	i := value.Index(at)
	if i < 0 || i >= len(vs) {
		value.Fail("QNT510", "Out of bounds, nth(%d)", i)
	}
	return vs[i]
}

func allListsUpTo(s, n value.Value) value.Value {
	all := []value.Value{value.NewList()}
	last := all
	// total is the number of elements in all lists. It also limits the number of lists.
	count, total := value.Value(value.Int(1)), value.Value(value.Int(0))
	for length := range max(0, value.Index(n)) {
		count = value.Mul(count, set(s).Size())
		if count == value.Value(value.Int(0)) {
			break
		}
		total = value.Add(total, value.Mul(count, value.Int(length+1)))
		value.Count(total, "The set of lists")
		var longer []value.Value
		for _, l := range last {
			for v := range set(s).All() {
				longer = append(longer, value.NewList(append(slices.Clone(list(l)), v)...))
			}
		}
		all = append(all, longer...)
		last = longer
	}
	return value.NewSet(all...)
}

// mapOf makes a map out of pairs. It refuses two values for one key, since the evaluators of Quint, TLC and Apalache take different
// ones, and say nothing.
func mapOf(operator string, pairs []value.Value) value.Value {
	keys, vals := make([]value.Value, len(pairs)), make([]value.Value, len(pairs))
	for i, p := range pairs {
		keys[i], vals[i] = p.(*value.Tuple).At(0), p.(*value.Tuple).At(1)
	}
	m := value.NewMap(keys, vals)
	if m.Len() == len(pairs) {
		return m
	}
	for _, p := range pairs {
		if k := p.(*value.Tuple).At(0); !value.Equal(m.Get(k), p.(*value.Tuple).At(1)) {
			value.Fail("QNT501", "Called '%s' with several values for the key %v", operator, k)
		}
	}
	return m
}

func init() {
	type (
		v    = value.Value
		call = func(...value.Value) value.Value
	)
	operators = map[string]builtin{
		"eq":  two(eq),
		"neq": two(neq),
		"not": one(not),
		"iff": two(eq),
		"and": until(false),
		"or":  until(true),
		"implies": {2, func(args []*node) expr {
			x, y := args[0].expr, args[1].expr
			return func(w *Worker, f frame) v { return boolean(!truth(x(w, f)) || truth(y(w, f))) }
		}},
		"ite": {3, func(args []*node) expr {
			c, x, y := args[0].expr, args[1].expr, args[2].expr
			return func(w *Worker, f frame) v {
				if truth(c(w, f)) {
					return x(w, f)
				}
				return y(w, f)
			}
		}},
		"matchVariant": {-1, func(args []*node) expr {
			m := newCases(args)
			return func(w *Worker, f frame) v { return m.choose(w, f).expr(w, f) }
		}},

		// These run as actions, except inside a plain condition.
		"actionAll": until(false),
		"actionAny": until(true),
		"assign": {2, func([]*node) expr {
			return func(*Worker, frame) v {
				value.Fail("QNT501", "An assignment needs an action around it")
				return nil
			}
		}},
		"assert": one(func(a v) v {
			if !truth(a) {
				value.Fail("QNT508", "Assertion failed")
			}
			return a
		}),

		"iadd":    two(value.Add),
		"isub":    two(value.Sub),
		"imul":    two(value.Mul),
		"idiv":    two(value.Div),
		"imod":    two(value.Mod),
		"ipow":    two(value.Pow),
		"iuminus": one(value.Neg),
		"ilt":     two(func(a, b v) v { return boolean(compare(a, b) < 0) }),
		"ilte":    two(func(a, b v) v { return boolean(compare(a, b) <= 0) }),
		"igt":     two(func(a, b v) v { return boolean(compare(a, b) > 0) }),
		"igte":    two(func(a, b v) v { return boolean(compare(a, b) >= 0) }),
		"to":      two(func(a, b v) v { return value.Interval(a, b) }),

		"Tup":     many(func(vs []v) v { return value.NewTuple(vs...) }),
		"item":    two(func(t, i v) v { return t.(*value.Tuple).At(value.Index(i) - 1) }),
		"variant": two(func(tag, x v) v { return value.NewVariant(tag.(*value.Str).Text(), x) }),
		"Rec":     {-1, record},
		"with":    {3, with},
		"field": {2, func(args []*node) expr {
			x, name := args[0].expr, text(args[1])
			return func(w *Worker, f frame) v { return x(w, f).(*value.Record).Field(name) }
		}},
		"fieldNames": one(func(r v) v {
			var names []v
			for _, n := range r.(*value.Record).Shape().Names() {
				names = append(names, value.NewStr(n))
			}
			return value.NewSet(names...)
		}),

		"Set":       many(func(vs []v) v { return value.NewSet(vs...) }),
		"in":        two(func(e, s v) v { return boolean(set(s).Has(e)) }),
		"contains":  two(func(s, e v) v { return boolean(set(s).Has(e)) }),
		"union":     two(func(a, b v) v { return value.Union(set(a), set(b)) }),
		"intersect": two(func(a, b v) v { return value.Intersect(set(a), set(b)) }),
		"exclude":   two(func(a, b v) v { return value.Exclude(set(a), set(b)) }),
		"subseteq":  two(func(a, b v) v { return boolean(value.Subset(set(a), set(b))) }),
		"size":      one(func(s v) v { return set(s).Size() }),
		"isFinite":  one(func(s v) v { return boolean(s != v(value.Integers) && s != v(value.Naturals)) }),
		"flatten":   one(func(s v) v { return value.Flatten(set(s)) }),
		"powerset":  one(func(s v) v { return value.Powerset(set(s)) }),
		"tuples": many(func(vs []v) v {
			sets := make([]value.Set, len(vs))
			for i, s := range vs {
				sets[i] = set(s)
			}
			return value.Product(sets...)
		}),
		"allListsUpTo": two(allListsUpTo),
		"getOnlyElement": one(func(s v) v {
			e := set(s).Finite().Elems()
			if len(e) != 1 {
				value.Fail("QNT505", "Called 'getOnlyElement' on a set with %d elements. Make sure the set has exactly one element.", len(e))
			}
			return e[0]
		}),
		"exists": quantifier(true),
		"forall": quantifier(false),
		"map": over(func(s v, f call) v {
			// This fails for a set that is too large to keep the results.
			out := make([]v, 0, value.Count(set(s).Size(), "The set"))
			for e := range set(s).All() {
				out = append(out, f(e))
			}
			return value.NewSet(out...)
		}),
		"filter": over(func(s v, f call) v {
			return value.Filter(set(s), func(e v) bool { return truth(f(e)) })
		}),
		"fold": fold(func(s v) []v { return set(s).Finite().Elems() }, false),

		"Map":       many(func(pairs []v) v { return mapOf("Map", pairs) }),
		"setToMap":  one(func(s v) v { return mapOf("setToMap", set(s).Finite().Elems()) }),
		"setOfMaps": two(func(a, b v) v { return value.Maps(set(a), set(b)) }),
		"mapBy": over(func(s v, f call) v {
			keys := slices.Clone(set(s).Finite().Elems())
			vals := make([]v, len(keys))
			for i, k := range keys {
				vals[i] = f(k)
			}
			return value.NewMap(keys, vals)
		}),
		"keys": one(func(m v) v { return m.(*value.Map).Keys() }),
		"get":  two(func(m, k v) v { return m.(*value.Map).Get(k) }),
		"set":  three(func(m, k, x v) v { return m.(*value.Map).Set(k, x) }),
		"put":  three(func(m, k, x v) v { return m.(*value.Map).Put(k, x) }),
		"setBy": {3, func(args []*node) expr {
			m, k, c := args[0].expr, args[1].expr, newCallback(args[2])
			return func(w *Worker, f frame) v {
				old := m(w, f).(*value.Map)
				key := k(w, f)
				return old.Set(key, c.ready(w, f)(old.Get(key)))
			}
		}},

		"List":    many(func(vs []v) v { return value.NewList(vs...) }),
		"nth":     two(func(l, i v) v { return element(list(l), i) }),
		"length":  one(func(l v) v { return value.Int(len(list(l))) }),
		"indices": one(func(l v) v { return value.Interval(value.Int(0), value.Int(len(list(l))-1)) }),
		"append":  two(func(l, e v) v { return value.NewList(append(slices.Clone(list(l)), e)...) }),
		"concat":  two(func(a, b v) v { return value.NewList(slices.Concat(list(a), list(b))...) }),
		"head": one(func(l v) v {
			if len(list(l)) == 0 {
				value.Fail("QNT505", "Called 'head' on an empty list")
			}
			return list(l)[0]
		}),
		"tail": one(func(l v) v {
			if len(list(l)) == 0 {
				value.Fail("QNT505", "Called 'tail' on an empty list")
			}
			return value.NewList(slices.Clone(list(l)[1:])...)
		}),
		"slice": three(func(l, from, to v) v {
			i, j := value.Index(from), value.Index(to)
			if i < 0 || i > j || j > len(list(l)) {
				value.Fail("QNT506", "slice(..., %d, %d) applied to a list of size %d", i, j, len(list(l)))
			}
			return value.NewList(slices.Clone(list(l)[i:j])...)
		}),
		"replaceAt": three(func(l, at, e v) v {
			i, vs := value.Index(at), slices.Clone(list(l))
			if i < 0 || i >= len(vs) {
				value.Fail("QNT510", "Out of bounds, replaceAt(%d)", i)
			}
			vs[i] = e
			return value.NewList(vs...)
		}),
		"range": two(func(a, b v) v {
			if compare(a, b) >= 0 {
				return value.NewList()
			}
			vs := make([]v, value.Count(value.Sub(b, a), "The range"))
			for i := range vs {
				vs[i] = value.Add(a, value.Int(i))
			}
			return value.NewList(vs...)
		}),
		"select": over(func(l v, f call) v {
			var out []v
			for _, e := range list(l) {
				if truth(f(e)) {
					out = append(out, e)
				}
			}
			return value.NewList(out...)
		}),
		"foldl": fold(list, false),
		"foldr": fold(list, true),
	}
}
