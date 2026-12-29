package lower

import (
	"fmt"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// kind is a way in which an expression depends on the state.
type kind int

const (
	// read is a variable that the value depends on.
	read kind = iota
	// temporal is a variable that a temporal formula depends on.
	temporal
	// update is a variable that an action assigns to.
	update
	// choice is there for a nondet.
	choice
	// mode is there for what the manual of Quint calls the Temporal mode: a temporal operator, enabled too, or a use of a temporal definition. The other kinds do not always show it,
	// since enabled only reads the state, and always(true) does nothing with it.
	mode
	kinds
)

// atom is a variable, or what a parameter does that is not known yet. For a choice, it is chosen, and for the Temporal mode, it is inMode.
type atom struct {
	v     *core.Var
	param *syntax.Param
	// of is which of the ways of the parameter this is.
	of kind
}

// chosen stands for a nondet, and inMode for something in the Temporal mode.
var (
	chosen = &core.Var{Name: "nondet", Short: "a nondet"}
	inMode = &core.Var{Name: "temporal", Short: "the Temporal mode"}
)

// usesMode says that there is something in the Temporal mode.
const usesMode = "uses enabled, another temporal operator or a temporal definition"

// set has no atom twice.
type set []atom

func union(sets ...set) set {
	var out set
	for _, s := range sets {
		for _, a := range s {
			if !slices.Contains(out, a) {
				out = append(out, a)
			}
		}
	}
	return out
}

// known returns the variables.
func (s set) known() set {
	return slices.DeleteFunc(slices.Clone(s), func(a atom) bool { return a.v == nil })
}

// open reports whether a parameter can add to the set.
func (s set) open() bool { return slices.ContainsFunc(s, func(a atom) bool { return a.v == nil }) }

func (s set) String() string {
	var names []string
	for _, a := range s.known() {
		names = append(names, a.v.Short)
	}
	if len(names) == 0 {
		return "no variable"
	}
	slices.Sort(names)
	return strings.Join(names, ", ")
}

// effect says what an expression does with the state.
type effect struct {
	sets [kinds]set
	// unknown is true for a definition with a mistake. It hides what follows from that.
	unknown bool
}

// addMode notes something in the Temporal mode, and what else can bring it: the arguments of a call do so even if nothing uses them.
func (e *effect) addMode(is bool, args ...effect) {
	for _, a := range args {
		e.sets[mode] = union(e.sets[mode], a.sets[mode])
	}
	if is {
		e.sets[mode] = union(e.sets[mode], set{{v: inMode}})
	}
}

// change puts something else in the place of each atom.
func (e effect) change(f func(atom) set) effect {
	out := effect{unknown: e.unknown}
	for k, s := range e.sets {
		for _, a := range s {
			out.sets[k] = union(out.sets[k], f(a))
		}
	}
	return out
}

// anything is the effect of a parameter of which nothing is known.
func anything(p *syntax.Param) (e effect) {
	for k := range e.sets {
		e.sets[k] = set{{param: p, of: kind(k)}}
	}
	return e
}

// qualifiers are in the order of Quint. A definition can do less than its qualifier allows, but not more.
var qualifiers = []string{"pureval", "val", "puredef", "def", "nondet", "action", "temporal", "run"}

func fits(least, qualifier string) bool {
	return slices.Index(qualifiers, least) <= slices.Index(qualifiers, qualifier)
}

// signature is what a definition does, and what its parameters are.
type signature struct {
	effect
	params []*syntax.Param
	// operator is true if it has parameters, or gives an operator.
	operator bool
}

// least returns the strictest qualifier that a definition can have. If it has the qualifier val and parameters, this is def, which is closest.
func (s signature) least(qualifier string) string {
	k := s.main()
	switch {
	case k == temporal || k == mode:
		return "temporal"
	case k == update || k == choice:
		return "action"
	case !s.operator && k == read:
		return "val"
	case !s.operator:
		return "pureval"
	case k == read || qualifier == "val":
		return "def"
	}
	return "puredef"
}

// main returns the kind that matters most, or kinds if there is none.
func (s signature) main() kind {
	for _, k := range []kind{temporal, mode, update, choice, read} {
		if len(s.own(k)) > 0 {
			return k
		}
	}
	return kinds
}

// own returns what a definition does by itself, and not because of what its parameters are.
func (s signature) own(k kind) set {
	var out set
	for _, a := range s.sets[k] {
		// The definition only passes on what the parameter does, also if it makes something temporal of an action. But with an assignment or next, it does something else
		// with a variable that the parameter only reads.
		passes := a.of == k || k == temporal && (a.of == update || a.of == choice)
		if a.v != nil || !passes && slices.Contains(s.params, a.param) {
			out = append(out, a)
		}
	}
	return out
}

// String says what the definition does, after its name.
func (s signature) String() string {
	k := s.main()
	switch k {
	case kinds:
		return s.parameters()
	case choice:
		return "chooses a value with nondet"
	case mode:
		return usesMode
	}
	verb := map[kind]string{read: "reads", temporal: "is temporal and depends on", update: "updates"}[k]
	if v := s.own(k).known(); len(v) > 0 {
		return fmt.Sprintf("%s %v", verb, v)
	}
	return verb + " what its parameters are"
}

// parameters says how many parameters a definition has, which are the problem if nothing else is.
func (s signature) parameters() string {
	if n := len(s.params); n > 1 {
		return fmt.Sprintf("has %d parameters", n)
	}
	return "has a parameter"
}

// check compares what a definition does with its qualifier.
func (b *builder) check(d *syntax.Decl, s signature) {
	if s.unknown {
		return
	}
	qualifier := d.Qualifier
	if qualifier == "invariant" || qualifier == "observation" {
		qualifier = "val"
	}
	least := s.least(qualifier)
	// Quint lets a run make a temporal formula of an action, but the Temporal mode is only for temporal.
	if fits(least, qualifier) && (qualifier != "run" || len(s.own(mode)) == 0) {
		return
	}
	if at := b.asTemporal; least == "temporal" && at != nil {
		b.fail(at.Span, "QNT200", "%s makes a temporal formula of an action, which only a temporal definition can do, and not %s %s%s",
			syntax.Symbol(at.Name), resolve.Kind(d), d.Name, hints[at.Name])
	}
	if qualifier != d.Qualifier {
		b.fail(d.Span, "QNT200", "%s %s can only read the state, but it %s", resolve.Kind(d), d.Name, s)
	}
	does := s.String()
	if qualifier == "val" && least == "def" {
		does = s.parameters()
	}
	b.fail(d.Span, "QNT200", "%s %s %s, so its qualifier must be %s", resolve.Kind(d), d.Name, does, resolve.Qualifier(least))
}

// noMode refuses something in the Temporal mode, also in what a call gives to a parameter. what says what must be there, and hint what to do.
func (b *builder) noMode(e effect, at syntax.Span, what, hint string) {
	for _, a := range e.sets[mode] {
		if a.v != nil {
			b.fail(at, "QNT200", "%s without enabled, other temporal operators and temporal definitions%s", what, hint)
		}
		b.without[a] = true
	}
}

var hints = map[string]string{
	"and":    ". Use all { ... } to combine actions",
	"or":     ". Use any { ... } for alternative actions",
	"exists": ". Use nondet x = S.oneOf() to pick a value in an action",
	"ite":    ". Put the nondet before the if",
}

// The rules of the built-in operators say for each argument what it can do with the state, and what this becomes in the result. The letters are r for reading, t for temporal, u
// for updating and c for a choice: ut means that an update in the argument becomes temporal in the result, and u- that it is no part of it. With ct, the result is temporal, and
// still a choice. An argument with > is an operator, and the rule is for its result. All arguments with uu have to update the same variables, and all with u+ different ones. A way
// that is missing is a mistake, so an empty rule is for a pure argument. An operator that is not in the table has the rule usual for all its arguments. The Temporal mode is not in the
// rules: it always goes on to the result, and only flows refuses it.
const (
	usual  = "rr tt ut"
	usualF = "> rr tt ut"
	branch = "rr tt uu cc"
)

var rules = map[string][]string{
	"exists": {usual, usualF}, "forall": {usual, usualF}, "filter": {usual, usualF}, "map": {usual, usualF},
	"mapBy": {usual, usualF}, "select": {usual, usualF},
	"fold": {usual, usual, usualF}, "foldl": {usual, usual, usualF}, "foldr": {usual, usual, usualF},
	"setBy": {"rr", "rr", "> rr"},

	"field": {"rr", ""}, "fieldNames": {"rr"}, "with": {"rr", "", "rr"}, "item": {"rr", ""},

	"always": {"rt tt"}, "eventually": {"rt tt"}, "next": {"rt"},
	"orKeep": {"rt tt ut ct", "rt"}, "mustChange": {"rt tt ut", "rt"},
	"weakFair": {"rt tt ut", "rt tt"}, "strongFair": {"rt tt ut", "rt tt"},
	"leadsTo": {"rt tt", "rt tt"}, "enabled": {"rr u- c-"},

	"assign": {"ru", "rr tt"},
	"ite":    {usual, branch, branch},
	"then":   {"rr uu cc", "rr uu cc"}, "expect": {"rr uu cc", "r-"}, "reps": {"", "> rr uu cc"}, "fail": {"rr uu cc"}, "assert": {"rr"},
	"variant":  {"", "rr uu"},
	"q::debug": {"rr", "rr"},
	"q::test":  {"", "", "", "u- c-", "rr uu cc", "rr"}, "q::testOnce": {"", "", "u- c-", "rr uu cc", "rr"},
}

// explicit has the operators in the Temporal mode. They are there to make temporal formulas of actions.
var explicit = map[string]bool{
	"always": true, "eventually": true, "next": true, "orKeep": true, "mustChange": true, "enabled": true,
	"weakFair": true, "strongFair": true, "leadsTo": true,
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
		text = "rr tt u+ cc"
	case op == "actionAny":
		text = branch
	case op == "matchVariant" && i == 0:
		// The operators get this value. Their results say what they do with it.
		text = "r- t- u-"
	case op == "matchVariant" && i%2 == 1:
		// This is only the name of a variant.
		text = ""
	case op == "matchVariant":
		text = "> rr uu cc"
	case rules[op] != nil:
		text = rules[op][i]
	}
	var out flow
	for f := range strings.FieldsSeq(text) {
		if f == ">" {
			out.operator = true
			continue
		}
		out.to[strings.IndexByte("rtuc", f[0])] = rune(f[1])
	}
	return out
}

// flows returns what a call of a built-in operator does, and checks its arguments. The effect of an operator as an argument is that of its result.
func (b *builder) flows(op string, args []effect, at places) (out effect) {
	symbol := syntax.Symbol(op)
	out.addMode(explicit[op], args...)
	var branches, parts []set
	for i, a := range args {
		r := rule(op, i)
		if op == "enabled" || i == 0 && (op == "weakFair" || op == "strongFair") {
			b.noMode(a, at.arg(i), symbol+" needs an action", "")
		}
		out.unknown = out.unknown || a.unknown
		for k, s := range a.sets[:mode] {
			switch r.to[k] {
			case 'r':
				out.sets[read] = union(out.sets[read], s)
			case 't':
				out.sets[temporal] = union(out.sets[temporal], s)
				if kind(k) == choice {
					out.sets[choice] = union(out.sets[choice], s)
				}
			case 'u':
				branches = append(branches, s)
			case 'c':
				out.sets[choice] = union(out.sets[choice], s)
			case '+':
				parts = append(parts, s)
			case 0:
				for _, a := range s {
					if a.v == nil {
						b.without[a] = true
					}
				}
				switch {
				case len(s.known()) == 0:
				case kind(k) == choice && b.temporal:
					// Nothing evaluates this.
					out.sets[temporal] = union(out.sets[temporal], s)
				case kind(k) == choice:
					b.fail(at.arg(i), "QNT200", "%s needs a value here, but this chooses one with nondet, which only an action can do%s", symbol, hints[op])
				default:
					way := map[kind]string{read: "reads", update: "updates", temporal: "is temporal and depends on"}[kind(k)]
					b.fail(at.arg(i), "QNT000", "this %s %v, which is not possible in an argument of %s", way, s, symbol)
				}
			}
		}
	}
	if out.unknown {
		return effect{unknown: true}
	}
	for i, s := range parts {
		for _, o := range parts[i+1:] {
			for _, a := range s.known() {
				if slices.Contains(o, a) {
					b.fail(at.call, "QNT202", "Multiple updates of variable %v in %s", set{a}, symbol)
				}
			}
			if len(s) > 0 && len(o) > 0 {
				b.needs(s, o)
			}
		}
	}
	for i, s := range branches {
		for _, o := range branches[i+1:] {
			if !within(s, o) || !within(o, s) {
				b.fail(at.call, "QNT000", "all actions in %s must update the same variables, but one updates %v, and another one %v", symbol, s, o)
			}
			b.needs(s, o)
		}
	}
	// The branches are the same, so one without parameters is the exact result. If all have some, each can know a variable that the others do not.
	if i := slices.IndexFunc(branches, func(s set) bool { return !s.open() }); i >= 0 {
		out.sets[update] = branches[i]
	} else {
		out.sets[update] = union(append(parts, branches...)...)
	}
	return out
}

// within reports whether a set can have all variables of another one.
func within(s, in set) bool {
	return in.open() || !slices.ContainsFunc(s.known(), func(a atom) bool { return !slices.Contains(in, a) })
}

// places are where a call and its arguments are.
type places struct {
	call syntax.Span
	args []arg
}

func (p places) arg(i int) syntax.Span {
	if i < len(p.args) && p.args[i].expr != nil {
		return p.args[i].expr.Span
	}
	return p.call
}
