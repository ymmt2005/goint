package effects

import (
	"fmt"
	"slices"

	"github.com/ymmt2005/goint/internal/syntax"
)

// modes are the qualifiers in the order of Quint. A definition can do less than its qualifier allows, but not more.
var modes = []string{"pureval", "val", "puredef", "def", "nondet", "action", "temporal", "run"}

func fits(mode, qualifier string) bool {
	return slices.Index(modes, mode) <= slices.Index(modes, qualifier)
}

// mode returns the strictest qualifier that a definition with an effect can have. If it has the qualifier val and parameters, this is
// def, which is closest.
func (c *checker) mode(e *effect, qualifier string) string {
	k := c.main(e)
	switch {
	case k == temporal:
		return "temporal"
	case k == update:
		return "action"
	case e.op == nil && k == read:
		return "val"
	case e.op == nil:
		return "pureval"
	case k == read || qualifier == "val":
		return "def"
	}
	return "puredef"
}

// main returns the way to use the state that matters most in an effect, or kinds if there is none.
func (c *checker) main(e *effect) kind {
	for _, k := range []kind{temporal, update, read} {
		if len(c.own(e, k)) > 0 {
			return k
		}
	}
	return kinds
}

// own returns the variables that a definition uses by itself, and not because of what its parameters are.
func (c *checker) own(e *effect, k kind) set {
	var params []syntax.Param
	if e.op != nil {
		if e.op.result == nil {
			return nil
		}
		params, e = e.op.params, e.op.result
	}
	var out set
	for _, a := range e.sets[k] {
		if a.param == nil {
			out = append(out, a)
			continue
		}
		// The definition only passes on what the parameter does, also if it makes something temporal of an action. But with an
		// assignment or next, it does something else with a variable that the parameter only reads.
		if a.kind == k || k == temporal && a.kind == update {
			continue
		}
		for i := range params {
			if &params[i] == a.param {
				out = append(out, a)
			}
		}
	}
	return out
}

// describe says what a definition does, after its name.
func (c *checker) describe(e *effect) string {
	k := c.main(e)
	if k == kinds {
		return parameters(e)
	}
	verb := map[kind]string{read: "reads", temporal: "is temporal and depends on", update: "updates"}[k]
	if v := c.own(e, k); len(v.variables()) > 0 {
		return fmt.Sprintf("%s %v", verb, v)
	}
	return verb + " what its parameters are"
}

// parameters says how many parameters a definition has, which are the problem if nothing else is.
func parameters(e *effect) string {
	if n := len(e.op.params); n > 1 {
		return fmt.Sprintf("has %d parameters", n)
	}
	return "has a parameter"
}
