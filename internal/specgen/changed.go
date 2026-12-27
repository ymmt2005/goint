package specgen

import (
	"math/rand/v2"
	"regexp"
	"slices"
	"strings"
)

var (
	// piece is a token of a spec, or space.
	piece = regexp.MustCompile(`"[^"]*"|0x[0-9a-fA-F_]+|[0-9][0-9_]*|[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*|=>|->|==|!=|<=|>=|\.\.\.|\s+|.`)
	word  = regexp.MustCompile(`^[A-Za-z_]`)

	qualifiers = []string{"val", "def", "pure val", "pure def", "action", "run", "temporal", "nondet", "invariant"}
	typeNames  = []string{"int", "bool", "str", "Color", "Set[int]", "List[bool]", "Opt[int]", "(int, bool)", "a"}
	literals   = []string{"1", "true", `"a"`, "Set()", "[]", "Red", "None", "(1, 2)", "{ a: 1 }", "Int"}
	operators  = []string{"map", "filter", "exists", "forall", "union", "contains", "in", "size", "length", "append", "head", "get", "keys", "put", "fold", "foldl", "select",
		"oneOf", "powerset", "flatten", "to", "tuples", "isFinite", "getOnlyElement", "always", "enabled", "then", "fail", "expect", "reps", "assign", "not", "and", "or",
		"eq", "iadd", "ilt", "Tup", "Rec", "Set", "List", "Map", "assert", "orKeep", "fieldNames", "with", "variant", "Some", "Leaf", "Line"}
	marks = []string{"(", ")", "{", "}", "[", "]", ",", ":", "=", "=>", ".", "'", "|", "->", "==", ";", "and", "_"}
)

// change picks the kind of a change. Most should pass the parser.
func change(r *rand.Rand) int {
	if r.IntN(6) == 0 {
		return []int{0, 1, 2, 8}[r.IntN(4)]
	}
	return []int{3, 4, 5, 6, 7, 9, 9}[r.IntN(7)]
}

// Changed writes a small spec with one change, which often makes it wrong.
func Changed(seed uint64) string {
	var m *Model
	// Several specs come from the same one. The change must be in the only file.
	for s := seed / 20 * 1000; m == nil || len(m.Files) > 1; s++ {
		m = NewModel(s, Options{Depth: 1, Tests: 1})
	}
	text := m.Files["main.qnt"]
	// The helpers at the start are the same in all specs.
	i := max(0, strings.Index(text, "action chosen"))
	return text[:i] + changeOne(rand.New(rand.NewPCG(seed, 1)), text[i:])
}

// changeOne makes one small change to a text.
func changeOne(r *rand.Rand, text string) string {
	tokens := piece.FindAllString(text, -1)
	var at []int
	for i, t := range tokens {
		if strings.TrimSpace(t) != "" {
			at = append(at, i)
		}
	}
	names := func() []string {
		var out []string
		for _, i := range at {
			if word.MatchString(tokens[i]) {
				out = append(out, tokens[i])
			}
		}
		return out
	}
	one := func(s []string) string { return s[r.IntN(len(s))] }
	for {
		k := r.IntN(len(at))
		i := at[k]
		t := tokens[i]
		with := t
		switch change(r) {
		case 0:
			with = ""
		case 1:
			with = t + " " + t
		case 2:
			if k+1 < len(at) {
				tokens[i], tokens[at[k+1]] = tokens[at[k+1]], tokens[i]
				return strings.Join(tokens, "")
			}
		case 3, 4:
			if !word.MatchString(t) {
				continue
			}
			with = one(names())
		case 9:
			if !slices.Contains(operators, t) {
				continue
			}
			with = one(operators)
		case 5:
			if slices.Contains(qualifiers, t) {
				with = one(qualifiers)
			} else {
				continue
			}
		case 6:
			if slices.Contains(typeNames, t) || slices.Contains([]string{"Set", "List", "Shape", "Tree", "Opt"}, t) {
				with = one(typeNames)
			} else {
				continue
			}
		case 7:
			if !regexp.MustCompile(`^["0-9]|^(true|false|Red|Green|None)$`).MatchString(t) {
				continue
			}
			with = one(literals)
		case 8:
			with = one(marks)
		}
		if with != t {
			tokens[i] = with
			return strings.Join(tokens, "")
		}
	}
}
