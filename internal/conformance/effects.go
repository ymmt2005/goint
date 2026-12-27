package conformance

import (
	"cmp"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/types"
)

// Effects are the mistakes that Quint finds in the effects of specs.
type Effects struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Specs has them for each text of effects.txt.
	Specs map[string][]Fault `json:"specs"`
	// Calls has them for each spec of EffectCalls, as text.
	Calls map[string]string `json:"calls"`
}

// Fault is a mistake with its code.
type Fault struct {
	Code string `json:"code"`
	Mistake
}

// FaultsOfQuint reads the output of quint typecheck. It leaves out mistakes in types.
func FaultsOfQuint(output []byte) ([]Fault, error) {
	var q quintTypes
	if err := json.Unmarshal(output, &q); err != nil {
		return nil, err
	}
	if q.Stage != "typechecking" {
		return nil, fmt.Errorf("Quint stops after the stage %q: %v", q.Stage, q.Errors)
	}
	out := []Fault{}
	for _, e := range q.Errors {
		m := errorCode.FindStringSubmatch(e.Explanation)
		if m == nil {
			return nil, fmt.Errorf("an error has no code: %s", e.Explanation)
		}
		if m[1] == "QNT000" && !aboutEffects.MatchString(e.Explanation) {
			continue
		}
		for _, l := range e.Locs {
			out = append(out, Fault{m[1], l.mistake()})
		}
	}
	slices.SortFunc(out, func(a, b Fault) int {
		return cmp.Or(cmp.Compare(a.File, b.File), cmp.Compare(a.Start, b.Start), cmp.Compare(a.End, b.End), cmp.Compare(a.Code, b.Code))
	})
	return slices.Compact(out), nil
}

var errorCode = regexp.MustCompile(`^\[(QNT\d+)\]`)

// moreCalls are calls of the built-in operators that are not in the case built_in of types.txt, or that need certain
// arguments there. The word after # is the type of the value to put there.
var moreCalls = map[string]string{
	"field":          `{ a: #int, b: #bool }.a`,
	"with_bool":      `{ a: true }.with("a", #bool)`,
	"assign_bool":    `assign(b, #bool)`,
	"enabled_assign": `enabled(assign(z, #int))`,
	"fold_any":       `Set(1).fold(#bool, (a, b) => any { a, #bool })`,
	"setBy_operator": `Map(1 -> #bool).setBy(#int, assert)`,
	"fieldNames":     `{ a: #int }.fieldNames()`,
	"with":           `{ a: 1 }.with("a", #int)`,
	"with_record":    `(if (#bool) { a: 1 } else { a: 2 }).with("a", 1)`,
	"item":           `(#int, #bool)._1`,
	"Tup":            `(#int, #bool)`,
	"Rec":            `{ a: #int, b: #bool }`,
	"variant":        `A(#bool)`,
	"matchVariant":   `match A(#bool) { | A(a) => #bool | B => #bool }`,
	"match_uses":     `match A(#bool) { | A(a) => a | B => #bool }`,
	"match_other":    `match A(#bool) { | A(a) => #bool | _ => #bool }`,
	"assign":         `assign(z, #int)`,
	"assign_to":      `assign(if (#bool) z else z, 1)`,
	"setBy_uses":     `Map(1 -> #int).setBy(#int, old => old)`,
	"map_uses":       `Set(#bool).map(a => a)`,
	"fold_uses":      `Set(#bool).fold(#bool, (a, b) => a and b)`,
	"reps_uses":      `reps(#int, i => i > #int)`,
}

// ways are what an expression can do with the state.
var ways = map[string]string{"reads": "x > 0", "temporal": "next(x) > 0", "updates": "x' = 1", "other": "y' = 1"}

// builtInCalls returns a function for each built-in operator, which writes a call of it. The function gets "true" for each place of a condition in the
// arguments, and returns what to write there. The types of the arguments are those in the case built_in of types.txt.
func builtInCalls(typeCases, work string) (map[string]func(arg func(string) string) string, error) {
	specs, err := Specs(typeCases)
	if err != nil {
		return nil, err
	}
	path := filepath.Join(work, "built_in.qnt")
	i := slices.IndexFunc(specs, func(s Spec) bool { return s.Name == "built_in" })
	if err := os.WriteFile(path, []byte(specs[i].Text), 0o644); err != nil {
		return nil, err
	}
	p, err := resolve.Load(path)
	if err != nil {
		return nil, err
	}
	info, err := types.Check(p)
	if err != nil {
		return nil, err
	}
	calls := map[string]func(arg func(string) string) string{}
	hole := regexp.MustCompile(`#(int|bool)`)
	for name, text := range moreCalls {
		calls[name] = func(arg func(string) string) string {
			return hole.ReplaceAllStringFunc(text, func(s string) string {
				if s == "#int" {
					return fmt.Sprintf("(if (%s) 1 else 2)", arg("true"))
				}
				return "(" + arg("true") + ")"
			})
		}
	}
	for _, m := range p.Modules {
		for _, d := range m.Decls {
			name, ok := strings.CutPrefix(d.Name, "b_")
			if !ok || d.Expr.Kind != syntax.Lambda || name == "assign" {
				continue
			}
			calls[name] = func(arg func(string) string) string {
				var args []string
				for i := range d.Expr.Params {
					args = append(args, sample(info.Params[&d.Expr.Params[i]], arg))
				}
				call := fmt.Sprintf("%s(%s)", d.Expr.Body.Name, strings.Join(args, ", "))
				if n := d.Expr.Body.Name; n == "oneOf" || n == "apalache::generate" {
					return fmt.Sprintf("{ nondet n = %s\n n == n }", call)
				}
				return call
			}
		}
	}
	return calls, nil
}

// EffectCalls makes specs with a call of each built-in operator. In each of them, one argument uses the state in one way, or
// two arguments update it.
func EffectCalls(typeCases, work string) (map[string]string, error) {
	calls, err := builtInCalls(typeCases, work)
	if err != nil {
		return nil, err
	}
	out := map[string]string{}
	for name, call := range calls {
		n := 0
		call(func(s string) string { n++; return s })
		add := func(suffix string, uses map[int]string) {
			i := -1
			text := call(func(s string) string {
				i++
				if way, ok := uses[i]; ok {
					return ways[way]
				}
				return s
			})
			out[name+suffix] = fmt.Sprintf(`module main {
  type T = A(bool) | B
  var x: int
  var y: int
  var z: int
  var b: bool
  pure def pure_def(q) = %[1]s
  def reads(q) = %[1]s
  action updates(q) = %[1]s
  temporal is_temporal(q) = %[1]s
}
`, text)
		}
		add("", nil)
		for i := range n {
			for _, way := range []string{"reads", "temporal", "updates"} {
				add(fmt.Sprintf(" %d %s", i, way), map[int]string{i: way})
			}
			for j := range i {
				add(fmt.Sprintf(" %d %d same", j, i), map[int]string{j: "updates", i: "updates"})
				add(fmt.Sprintf(" %d %d other", j, i), map[int]string{j: "updates", i: "other"})
			}
		}
	}
	return out, nil
}

// sample writes a value of a type. A condition in it comes from arg.
func sample(t *types.Type, arg func(string) string) string {
	t = t.Value()
	switch t.Kind {
	case syntax.BoolType, syntax.TypeVar:
		return arg("true")
	case syntax.OperType:
		n := len(t.Args) - 1
		var params []string
		for i := range n {
			params = append(params, fmt.Sprintf("_%c", 'a'+i))
		}
		return fmt.Sprintf("(%s) => %s", strings.Join(params, ", "), sample(t.Args[n], arg))
	}
	var plain func(t *types.Type) string
	plain = func(t *types.Type) string {
		t = t.Value()
		switch t.Kind {
		case syntax.IntType:
			return "1"
		case syntax.StrType:
			return `"s"`
		case syntax.SetType:
			return fmt.Sprintf("Set(%s)", plain(t.Args[0]))
		case syntax.ListType:
			return fmt.Sprintf("List(%s)", plain(t.Args[0]))
		case syntax.MapType:
			return fmt.Sprintf("Map(%s -> %s)", plain(t.Args[0]), plain(t.Args[1]))
		case syntax.TupleType:
			var parts []string
			for _, f := range t.Fields {
				parts = append(parts, plain(f.Type))
			}
			return "(" + strings.Join(parts, ", ") + ")"
		}
		return "true"
	}
	return fmt.Sprintf("if (%s) %[2]s else %[2]s", arg("true"), plain(t))
}

// FaultText writes the codes and lines of mistakes. After an error with QNT000, Quint does not look at the next definitions, and after
// one with QNT202, goint does not look at the rest of the definition, so nothing else counts then. Quint puts QNT202 at the
// declaration of the variable, and QNT205 at the nondet, which is less helpful, so they have no line here.
func FaultText(text string, faults []Fault) string {
	var out []string
	for _, code := range []string{"QNT000", "QNT202", "QNT205"} {
		if slices.ContainsFunc(faults, func(f Fault) bool { return f.Code == code }) {
			return code
		}
	}
	for _, f := range faults {
		out = append(out, fmt.Sprintf("%d:%s", 1+strings.Count(text[:f.Start], "\n"), f.Code))
	}
	slices.Sort(out)
	return strings.Join(slices.Compact(out), " ")
}

// FaultsOf returns the mistakes that goint has found.
func FaultsOf(errs syntax.Errors) []Fault {
	var out []Fault
	for _, e := range errs {
		out = append(out, Fault{e.Code, Mistake{filepath.Base(e.Pos.File.Path), e.Pos.Offset, e.End}})
	}
	return out
}
