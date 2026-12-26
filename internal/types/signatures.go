package types

import (
	"fmt"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/syntax"
)

// signatures has the types of the built-in operators that have one. The operators for records,
// tuples and variants have rules of their own, and so do those that take any number of
// arguments.
var signatures = sync.OnceValue(func() map[string]*Type {
	const text = `
		Nat, Int: Set[int]
		Bool: Set[bool]

		eq, neq: (a, a) => bool
		iff, implies: (bool, bool) => bool
		not: (bool) => bool

		exists, forall: (Set[a], (a) => bool) => bool
		in: (a, Set[a]) => bool
		contains: (Set[a], a) => bool
		union, intersect, exclude: (Set[a], Set[a]) => Set[a]
		subseteq: (Set[a], Set[a]) => bool
		filter: (Set[a], (a) => bool) => Set[a]
		map: (Set[a], (a) => b) => Set[b]
		fold: (Set[a], b, (b, a) => b) => b
		powerset: (Set[a]) => Set[Set[a]]
		flatten: (Set[Set[a]]) => Set[a]
		allLists: (Set[a]) => Set[List[a]]
		allListsUpTo: (Set[a], int) => Set[List[a]]
		getOnlyElement, chooseSome, oneOf: (Set[a]) => a
		isFinite: (Set[a]) => bool
		size: (Set[a]) => int

		get: (a -> b, a) => b
		keys: (a -> b) => Set[a]
		mapBy: (Set[a], (a) => b) => a -> b
		setToMap: (Set[(a, b)]) => a -> b
		setOfMaps: (Set[a], Set[b]) => Set[a -> b]
		set, put: (a -> b, a, b) => a -> b
		setBy: (a -> b, a, (b) => b) => a -> b

		append: (List[a], a) => List[a]
		concat: (List[a], List[a]) => List[a]
		head: (List[a]) => a
		tail: (List[a]) => List[a]
		length: (List[a]) => int
		nth: (List[a], int) => a
		indices: (List[a]) => Set[int]
		replaceAt: (List[a], int, a) => List[a]
		slice: (List[a], int, int) => List[a]
		range: (int, int) => List[int]
		select: (List[a], (a) => bool) => List[a]
		foldl: (List[a], b, (b, a) => b) => b
		foldr: (List[a], b, (a, b) => b) => b

		iadd, isub, imul, idiv, imod, ipow: (int, int) => int
		ilt, igt, ilte, igte: (int, int) => bool
		to: (int, int) => Set[int]
		iuminus: (int) => int

		always, eventually, enabled: (bool) => bool
		next: (a) => a
		orKeep, mustChange, weakFair, strongFair: (bool, a) => bool
		leadsTo: (bool, bool) => bool

		assign: (a, a) => bool
		ite: (bool, a, a) => a
		then, expect: (bool, bool) => bool
		reps: (int, (int) => bool) => bool
		fail, assert: (bool) => bool
		q::debug: (str, a) => a
		q::lastTrace: List[a]
		q::test: (int, int, int, bool, bool, bool) => bool
		q::testOnce: (int, int, bool, bool, bool) => bool
		apalache::generate: (int) => a`

	// The parser of Quint reads the types, as those of constants.
	var source strings.Builder
	source.WriteString("module signatures {\n")
	var names [][]string
	for l := range strings.Lines(text) {
		if ops, t, ok := strings.Cut(strings.TrimSpace(l), ": "); ok {
			fmt.Fprintf(&source, "const c%d: %s\n", len(names), t)
			names = append(names, strings.Split(ops, ", "))
		}
	}
	source.WriteString("}")
	f, err := syntax.Parse("signatures", source.String())
	if err != nil {
		panic(err)
	}
	out := map[string]*Type{}
	c := &checker{level: 1}
	for i, d := range f.Modules[0].Decls {
		t := c.convert(d.Type, &scope{})
		(&checker{}).generalize(t)
		for _, n := range names[i] {
			out[n] = t
		}
	}
	return out
})

// signature returns the type of a built-in operator for a number of arguments, or nil.
func (c *checker) signature(name string, n int) *Type {
	if t := signatures()[name]; t != nil {
		return c.instantiate(t)
	}
	args := make([]*Type, n+1)
	fill := func(arg, result *Type) *Type {
		for i := range n {
			args[i] = arg
		}
		args[n] = result
		return newType(syntax.OperType, args...)
	}
	switch name {
	case "and", "or", "actionAll", "actionAny":
		return fill(boolType, boolType)
	case "Set":
		t := c.fresh()
		return fill(t, newType(syntax.SetType, t))
	case "List":
		t := c.fresh()
		return fill(t, newType(syntax.ListType, t))
	case "Map":
		k, v := c.fresh(), c.fresh()
		return fill(newTuple(k, v), newType(syntax.MapType, k, v))
	case "tuples":
		var items []*Type
		for i := range n {
			t := c.fresh()
			items = append(items, t)
			args[i] = newType(syntax.SetType, t)
		}
		args[n] = newType(syntax.SetType, newTuple(items...))
		return newType(syntax.OperType, args...)
	}
	return nil
}

// symbols are how the source writes some operators.
var symbols = map[string]string{
	"iadd": "+", "isub": "-", "imul": "*", "idiv": "/", "imod": "%", "ipow": "^", "iuminus": "-",
	"ilt": "<", "igt": ">", "ilte": "<=", "igte": ">=", "eq": "==", "neq": "!=", "ite": "if",
	"actionAll": "all", "actionAny": "any",
}

func symbol(op string) string {
	if s := symbols[op]; s != "" {
		return s
	}
	return op
}
