package effects

import (
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// The rules of the built-in operators say for each argument what it can do with the state, and what this becomes in the
// result. The letters are r for reading, t for temporal and u for updating: ut means that an update in the argument becomes
// temporal in the result, and u- that it is no part of it. An argument with > is an operator, and the rule is for its result. All
// arguments with uu have to update the same variables, and all with u+ different ones. A way that is missing is a mistake, so an
// empty rule is for a pure argument. An operator that is not in the table has the rule usual for all its arguments.
const (
	usual  = "rr tt ut"
	usualF = "> rr tt ut"
	branch = "rr tt uu"
)

var rules = map[string][]string{
	"exists": {usual, usualF}, "forall": {usual, usualF}, "filter": {usual, usualF}, "map": {usual, usualF},
	"mapBy": {usual, usualF}, "select": {usual, usualF},
	"fold": {usual, usual, usualF}, "foldl": {usual, usual, usualF}, "foldr": {usual, usual, usualF},
	"setBy": {"rr", "rr", "> rr"},

	"field": {"rr", ""}, "fieldNames": {"rr"}, "with": {"rr", "", "rr"}, "item": {"rr", ""},

	"always": {"rt tt"}, "eventually": {"rt tt"}, "next": {"rt"},
	"orKeep": {"rt tt ut", "rt"}, "mustChange": {"rt tt ut", "rt"},
	"weakFair": {"rt tt ut", "rt tt"}, "strongFair": {"rt tt ut", "rt tt"},
	"leadsTo": {"rt tt", "rt tt"}, "enabled": {"rr u-"},

	"assign": {"ru", "rr tt"},
	"ite":    {usual, branch, branch},
	"then":   {"rr uu", "rr uu"}, "expect": {"rr uu", "r-"}, "reps": {"", "> rr uu"}, "fail": {"rr uu"}, "assert": {"rr"},
	"variant":  {"", "rr uu"},
	"q::debug": {"rr", "rr"},
	"q::test":  {"", "", "", "u-", "rr uu", "rr"}, "q::testOnce": {"", "", "u-", "rr uu", "rr"},
}

// flow says what becomes of the ways to use the state in an argument: the second letter for each way, or 0.
type flow struct {
	to       [kinds]rune
	operator bool
}

// rule returns the rule for one argument.
func rule(op string, i int) flow {
	text := usual
	switch {
	case op == "actionAll":
		text = "rr tt u+"
	case op == "actionAny":
		text = branch
	case op == "matchVariant" && i == 0:
		// The operators get this value. Their results say what they do with it.
		text = "r- t- u-"
	case op == "matchVariant" && i%2 == 1:
		text = ""
	case op == "matchVariant":
		text = "> rr uu"
	case rules[op] != nil:
		text = rules[op][i]
	}
	var out flow
	for _, f := range strings.Fields(text) {
		if f == ">" {
			out.operator = true
			continue
		}
		out.to[strings.IndexByte("rtu", f[0])] = rune(f[1])
	}
	return out
}

// builtin finds the effect of a call of a built-in operator.
func (c *checker) builtin(op string, args []*effect, at places) *effect {
	out := &effect{}
	var branches, parts []set
	for i, a := range args {
		r := rule(op, i)
		if r.operator {
			a = c.apply(a, given(op, args, i), at.arg(i))
		} else if a.op != nil {
			c.fail(at.arg(i), "QNT000", "an operator cannot be an argument of %s here", syntax.Symbol(op))
		}
		out.unknown = out.unknown || a.unknown
		for k, s := range a.sets {
			switch r.to[k] {
			case 'r':
				out.sets[read] = union(out.sets[read], s)
			case 't':
				out.sets[temporal] = union(out.sets[temporal], s)
			case 'u':
				branches = append(branches, s)
			case '+':
				parts = append(parts, s)
			case 0:
				c.need(&need{none, kind(k), []set{s}, at.arg(i), op}, at.arg(i))
			}
		}
	}
	if out.unknown {
		return &effect{unknown: true}
	}
	c.need(&need{distinct, update, parts, at.call, op}, at.call)
	c.need(&need{equal, update, branches, at.call, op}, at.call)
	// The branches are the same, so one without symbols is the exact result. If all have symbols, each can know a variable
	// that the others do not.
	if i := slices.IndexFunc(branches, func(s set) bool { return !s.open() }); i >= 0 {
		out.sets[update] = branches[i]
	} else {
		out.sets[update] = union(append(parts, branches...)...)
	}
	return out
}

// given returns what a built-in operator gives to the operator that is its argument i. For fold, this is not the order of the
// evaluation, but that of Quint. It makes no difference, since both are a part of the result.
func given(op string, args []*effect, i int) []*effect {
	switch op {
	case "matchVariant", "setBy", "reps":
		return args[:1]
	}
	var out []*effect
	for _, a := range args[:i] {
		// Elements of a set are no updates.
		b := *a
		b.sets[update] = nil
		out = append(out, &b)
	}
	return out
}

// places are where a call and its arguments are. There are no arguments if the operator is one itself.
type places struct {
	call syntax.Span
	args []*syntax.Expr
}

func (p places) arg(i int) syntax.Span {
	if i < len(p.args) {
		return p.args[i].Span
	}
	return p.call
}
