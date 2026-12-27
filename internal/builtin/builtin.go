// Package builtin has the built-in operators of Quint whose arguments are always evaluated, each exactly once and from left to right. The others, such as
// and, if and match, belong to an evaluator. So do exists and forall, since they can stop early.
package builtin

import (
	"slices"

	"github.com/ymmt2005/goint/internal/value"
)

type v = value.Value

// Call calls an operator that is an argument. If it has one parameter, b is nil. Nobody may keep a Call.
type Call = func(a, b value.Value) value.Value

// One has the operators with one argument.
var One = map[string]func(a value.Value) value.Value{
	"not": func(a v) v { return boolean(!truth(a)) },
	"assert": func(a v) v {
		if !truth(a) {
			value.Fail("QNT508", "Assertion failed")
		}
		return a
	},
	"iuminus": value.Neg,
	"fieldNames": func(r v) v {
		var names []v
		for _, n := range r.(*value.Record).Shape().Names() {
			names = append(names, value.NewStr(n))
		}
		return value.NewSet(names...)
	},
	"size":     func(s v) v { return set(s).Size() },
	"isFinite": func(s v) v { return boolean(s != v(value.Integers) && s != v(value.Naturals)) },
	"flatten":  func(s v) v { return value.Flatten(set(s)) },
	"powerset": func(s v) v { return value.Powerset(set(s)) },
	"getOnlyElement": func(s v) v {
		e := set(s).Finite().Elems()
		if len(e) != 1 {
			value.Fail("QNT505", "Called 'getOnlyElement' on a set with %d elements. Make sure the set has exactly one element.", len(e))
		}
		return e[0]
	},
	// The order of value.Compare is the same in every run, so this is always the same element. For integers, it is the smallest one, as in TLC and in the manual of Quint.
	"chooseSome": func(s v) v {
		e := set(s).Finite().Elems()
		if len(e) == 0 {
			value.Fail("QNT505", "Called 'chooseSome' on an empty set")
		}
		return e[0]
	},
	"setToMap": func(s v) v { return mapOf("setToMap", set(s).Finite().Elems()) },
	"keys":     func(m v) v { return m.(*value.Map).Keys() },
	"length":   func(l v) v { return value.Int(len(list(l))) },
	"indices":  func(l v) v { return value.Interval(value.Int(0), value.Int(len(list(l))-1)) },
	"head": func(l v) v {
		if len(list(l)) == 0 {
			value.Fail("QNT505", "Called 'head' on an empty list")
		}
		return list(l)[0]
	},
	"tail": func(l v) v {
		if len(list(l)) == 0 {
			value.Fail("QNT505", "Called 'tail' on an empty list")
		}
		return value.NewList(slices.Clone(list(l)[1:])...)
	},
}

// Two has those with two.
var Two = map[string]func(a, b value.Value) value.Value{
	"eq":           func(a, b v) v { return boolean(value.Equal(a, b)) },
	"neq":          func(a, b v) v { return boolean(!value.Equal(a, b)) },
	"iff":          func(a, b v) v { return boolean(value.Equal(a, b)) },
	"iadd":         value.Add,
	"isub":         value.Sub,
	"imul":         value.Mul,
	"idiv":         value.Div,
	"imod":         value.Mod,
	"ipow":         value.Pow,
	"ilt":          func(a, b v) v { return boolean(compare(a, b) < 0) },
	"ilte":         func(a, b v) v { return boolean(compare(a, b) <= 0) },
	"igt":          func(a, b v) v { return boolean(compare(a, b) > 0) },
	"igte":         func(a, b v) v { return boolean(compare(a, b) >= 0) },
	"to":           func(a, b v) v { return value.Interval(a, b) },
	"item":         func(t, i v) v { return t.(*value.Tuple).At(value.Index(i) - 1) },
	"variant":      func(tag, x v) v { return value.NewVariant(tag.(*value.Str).Text(), x) },
	"in":           func(e, s v) v { return boolean(set(s).Has(e)) },
	"contains":     func(s, e v) v { return boolean(set(s).Has(e)) },
	"union":        func(a, b v) v { return value.Union(set(a), set(b)) },
	"intersect":    func(a, b v) v { return value.Intersect(set(a), set(b)) },
	"exclude":      func(a, b v) v { return value.Exclude(set(a), set(b)) },
	"subseteq":     func(a, b v) v { return boolean(value.Subset(set(a), set(b))) },
	"allListsUpTo": allListsUpTo,
	"setOfMaps":    func(a, b v) v { return value.Maps(set(a), set(b)) },
	"get":          func(m, k v) v { return m.(*value.Map).Get(k) },
	"nth":          func(l, i v) v { return element(list(l), i) },
	"append":       func(l, e v) v { return value.NewList(append(slices.Clone(list(l)), e)...) },
	"concat":       func(a, b v) v { return value.NewList(slices.Concat(list(a), list(b))...) },
	"range": func(a, b v) v {
		if compare(a, b) >= 0 {
			return value.NewList()
		}
		vs := make([]v, value.Count(value.Sub(b, a), "The range"))
		for i := range vs {
			vs[i] = value.Add(a, value.Int(i))
		}
		return value.NewList(vs...)
	},
}

// Three has those with three.
var Three = map[string]func(a, b, c value.Value) value.Value{
	"set": func(m, k, x v) v { return m.(*value.Map).Set(k, x) },
	"put": func(m, k, x v) v { return m.(*value.Map).Put(k, x) },
	"slice": func(l, from, to v) v {
		i, j := value.Index(from), value.Index(to)
		if i < 0 || i > j || j > len(list(l)) {
			value.Fail("QNT506", "slice(..., %d, %d) applied to a list of size %d", i, j, len(list(l)))
		}
		return value.NewList(slices.Clone(list(l)[i:j])...)
	},
	"replaceAt": func(l, at, e v) v {
		i, vs := value.Index(at), slices.Clone(list(l))
		if i < 0 || i >= len(vs) {
			value.Fail("QNT510", "Out of bounds, replaceAt(%d)", i)
		}
		vs[i] = e
		return value.NewList(vs...)
	},
}

// Many has those with any number.
var Many = map[string]func(vs []value.Value) value.Value{
	"Tup": func(vs []v) v { return value.NewTuple(vs...) },
	"Set": func(vs []v) v { return value.NewSet(vs...) },
	"tuples": func(vs []v) v {
		sets := make([]value.Set, len(vs))
		for i, s := range vs {
			sets[i] = set(s)
		}
		return value.Product(sets...)
	},
	"Map":  func(pairs []v) v { return mapOf("Map", pairs) },
	"List": func(vs []v) v { return value.NewList(vs...) },
}

// Over has those with a value and an operator.
var Over = map[string]func(of value.Value, call Call) value.Value{
	"map": func(s v, f Call) v {
		// This fails for a set that is too large to keep the results.
		out := make([]v, 0, value.Count(set(s).Size(), "The set"))
		if finite, ok := s.(*value.FiniteSet); ok {
			// This needs no iterator.
			for _, e := range finite.Elems() {
				out = append(out, f(e, nil))
			}
			return value.NewSet(out...)
		}
		for e := range set(s).All() {
			out = append(out, f(e, nil))
		}
		return value.NewSet(out...)
	},
	"filter": func(s v, f Call) v {
		return value.Filter(set(s), func(e v) bool { return truth(f(e, nil)) })
	},
	"mapBy": func(s v, f Call) v {
		keys := slices.Clone(set(s).Finite().Elems())
		vals := make([]v, len(keys))
		for i, k := range keys {
			vals[i] = f(k, nil)
		}
		return value.NewMap(keys, vals)
	},
	"select": func(l v, f Call) v {
		var out []v
		for _, e := range list(l) {
			if truth(f(e, nil)) {
				out = append(out, e)
			}
		}
		return value.NewList(out...)
	},
}

// OverTwo has those with two values and an operator.
var OverTwo = map[string]func(a, b value.Value, call Call) value.Value{
	"fold":  fold(func(s v) []v { return set(s).Finite().Elems() }, false),
	"foldl": fold(list, false),
	"foldr": fold(list, true),
	"setBy": func(m, k v, f Call) v {
		old := m.(*value.Map)
		return old.Set(k, f(old.Get(k), nil))
	},
}

func fold(elems func(v) []v, fromRight bool) func(of, start v, call Call) v {
	return func(of, acc v, call Call) v {
		vs := elems(of)
		if fromRight {
			for _, e := range slices.Backward(vs) {
				acc = call(e, acc)
			}
			return acc
		}
		for _, e := range vs {
			acc = call(acc, e)
		}
		return acc
	}
}

func set(v value.Value) value.Set      { return v.(value.Set) }
func list(v value.Value) []value.Value { return v.(*value.List).Elems() }
func compare(a, b value.Value) int     { return value.CompareInt(a, b) }
func boolean(b bool) value.Value       { return value.Bool(b) }
func truth(v value.Value) bool         { return bool(v.(value.Bool)) }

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
