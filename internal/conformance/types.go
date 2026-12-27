package conformance

import (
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

// Types are the types that a program has.
type Types struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Flags are the flags of quint typecheck, without the dashes.
	Flags []string `json:"flags"`
	// Specs has them for each file, and for each text of types.txt.
	Specs map[string]Typed `json:"specs"`
}

// Typed is the result for a spec. It has types or mistakes.
type Typed struct {
	// Types has a line for each declaration. It starts with the name and the type of the
	// declaration, and goes on with those of the definitions and parameters inside.
	Types Tree `json:"types,omitempty"`
	// Mistakes are the parts of the source with a wrong type.
	Mistakes []Mistake `json:"mistakes,omitempty"`
}

// Mistake is a part of a file, as the offsets of its first byte and of the end.
type Mistake struct {
	File  string `json:"file"`
	Start int    `json:"start"`
	End   int    `json:"end"`
}

// typeWriter writes types in one form, for goint and for Quint. A variable is a number, since the two
// have other names for it.
type typeWriter struct {
	strings.Builder
	vars map[any]int
}

func (w *typeWriter) variable(v any) {
	if _, ok := w.vars[v]; !ok {
		w.vars[v] = len(w.vars)
	}
	fmt.Fprintf(w, "$%d", w.vars[v])
}

func (w *typeWriter) list(open string, n int, write func(i int), closing string) {
	w.WriteString(open)
	for i := range n {
		if i > 0 {
			w.WriteString(", ")
		}
		write(i)
	}
	w.WriteString(closing)
}

func (w *typeWriter) of(t *types.Type) {
	t = t.Value()
	args := func(open string, n int, closing string) {
		w.list(open, n, func(i int) { w.of(t.Args[i]) }, closing)
	}
	switch t.Kind {
	case syntax.TypeVar:
		w.variable(t)
	case syntax.TypeName:
		w.WriteString(t.Decl.Name)
	case syntax.OperType:
		n := len(t.Args) - 1
		args("(", n, ") => ")
		w.of(t.Args[n])
	case syntax.TupleType, syntax.RecType, syntax.SumType:
		w.list(string(t.Kind)+"{", len(t.Fields), func(i int) {
			w.WriteString(t.Fields[i].Name + ": ")
			w.of(t.Fields[i].Type)
		}, "")
		if t.Rest != nil && !isOne(t.Kind, len(t.Fields)) {
			w.WriteString(" | ")
			w.variable(t.Rest)
		}
		w.WriteString("}")
	default:
		args(string(t.Kind)+"[", len(t.Args), "]")
	}
}

// isOne reports whether a type is a sum with one variant. If a match has a case for it and the case _,
// Quint does not find out that there are no others.
func isOne(kind syntax.TypeKind, fields int) bool { return kind == syntax.SumType && fields == 1 }

// TypesOf writes the types of a program and of all its expressions. Assumptions are left out,
// since Quint does not always check them.
func TypesOf(p *resolve.Program, info *types.Info) Tree {
	text := func(t *types.Type) string {
		w := typeWriter{vars: map[any]int{}}
		w.of(t)
		return w.String()
	}
	out := Tree{}
	for _, m := range p.Modules {
		lines := []string{}
		for _, d := range m.Decls {
			var parts []string
			var expr func(e *syntax.Expr)
			expr = func(e *syntax.Expr) {
				parts = append(parts, text(info.Exprs[e]))
				for _, a := range e.Args {
					expr(a)
				}
				for i := range e.Params {
					parts = append(parts, e.Params[i].Name+": "+text(info.Params[&e.Params[i]]))
				}
				if e.Def != nil {
					parts = append(parts, e.Def.Name+": "+text(info.Decls[e.Def]))
					expr(e.Def.Expr)
				}
				if e.Body != nil {
					expr(e.Body)
				}
			}
			switch d.Kind {
			case syntax.Const, syntax.Var, syntax.OpDef:
				parts = append(parts, d.Name+": "+text(info.Decls[d]))
			case syntax.Instance:
				parts = append(parts, "instance "+d.Module)
			default:
				continue
			}
			if d.Expr != nil {
				expr(d.Expr)
			}
			for _, o := range d.Overrides {
				expr(o.Expr)
			}
			lines = append(lines, plain(strings.Join(parts, " ; ")))
		}
		slices.Sort(lines)
		out[m.Name] = lines
	}
	return out
}

// quintTypes is the output of quint typecheck.
type quintTypes struct {
	Stage   string
	Modules []*jsonNode
	Table   map[string]*jsonNode
	Types   map[string]struct{ Type *jsonNode }
	Errors  []struct {
		Explanation string
		Locs        []location
	}
}

type location struct {
	Source     string
	Start, End struct{ Index int }
}

func (l location) mistake() Mistake {
	return Mistake{l.Source[strings.LastIndexAny(l.Source, `/\`)+1:], l.Start.Index, l.End.Index + 1}
}

func (q *quintTypes) row(w *typeWriter, n *jsonNode) (fields []*jsonNode, rest string) {
	for n != nil && n.Kind == "row" {
		fields = append(fields, decode[[]*jsonNode](n.Fields)...)
		n = n.Other
	}
	if n != nil && n.Kind == "var" {
		rest = n.Name
	}
	return fields, rest
}

func (q *quintTypes) write(w *typeWriter, n *jsonNode) {
	switch n.Kind {
	case "const":
		if d := q.Table[string(n.ID)]; d != nil && d.Type != nil {
			q.write(w, d.Type)
			return
		}
		w.WriteString(n.Name[strings.LastIndex(n.Name, ":")+1:])
	case "var":
		w.variable(n.Name)
	case "set", "list":
		w.WriteString(n.Kind + "[")
		q.write(w, n.Elem)
		w.WriteString("]")
	case "fun":
		w.WriteString("fun[")
		q.write(w, n.Arg)
		w.WriteString(", ")
		q.write(w, n.Res)
		w.WriteString("]")
	case "oper":
		args := decode[[]*jsonNode](n.Args)
		w.list("(", len(args), func(i int) { q.write(w, args[i]) }, ") => ")
		q.write(w, n.Res)
	case "tup", "rec", "sum":
		row := decode[*jsonNode](n.Fields)
		fields, rest := q.row(w, row)
		slices.SortStableFunc(fields, func(a, b *jsonNode) int { return strings.Compare(a.FieldName, b.FieldName) })
		fields = slices.CompactFunc(fields, func(a, b *jsonNode) bool { return a.FieldName == b.FieldName })
		w.list(n.Kind+"{", len(fields), func(i int) {
			w.WriteString(fields[i].FieldName + ": ")
			q.write(w, fields[i].FieldType)
		}, "")
		if rest != "" && !isOne(syntax.TypeKind(n.Kind), len(fields)) {
			w.WriteString(" | ")
			w.variable("row " + rest)
		}
		w.WriteString("}")
	default:
		w.WriteString(n.Kind + "[]")
	}
}

// aboutEffects finds the errors about effects, which can have the same code as those about types. Words such as
// Pure alone can be names in the spec.
var aboutEffects = regexp.MustCompile(`(?m)[Ii]nfer(ring)? effect|unify entities \[|\b(Read|Update|Temporal)\[|unify Pure and|and Pure$`)

// WrongNames reads the output of quint typecheck for a spec that Quint refuses only since it does not find a name, or finds two. It returns the places.
func WrongNames(output []byte) (t Typed, ok bool) {
	var q quintTypes
	if err := json.Unmarshal(output, &q); err != nil || q.Stage != "parsing" {
		return Typed{}, false
	}
	for _, e := range q.Errors {
		if !strings.HasPrefix(e.Explanation, "[QNT404]") && !strings.HasPrefix(e.Explanation, "[QNT101]") {
			return Typed{}, false
		}
		for _, l := range e.Locs {
			t.Mistakes = append(t.Mistakes, l.mistake())
		}
	}
	return t, len(t.Mistakes) > 0
}

// TypesOfQuint reads the output of quint typecheck. For a spec that is refused, it returns the
// mistakes that are about types.
func TypesOfQuint(output []byte) (Typed, error) {
	var q quintTypes
	if err := json.Unmarshal(output, &q); err != nil {
		return Typed{}, err
	}
	if q.Stage != "typechecking" {
		return Typed{}, fmt.Errorf("Quint stops after the stage %q: %v", q.Stage, q.Errors)
	}
	var out Typed
	for _, e := range q.Errors {
		if !strings.HasPrefix(e.Explanation, "[QNT000]") || aboutEffects.MatchString(e.Explanation) {
			continue
		}
		for _, l := range e.Locs {
			if m := l.mistake(); !slices.Contains(out.Mistakes, m) {
				out.Mistakes = append(out.Mistakes, m)
			}
		}
	}
	if len(out.Mistakes) > 0 {
		return out, nil
	}
	text := func(n *jsonNode) string {
		t := q.Types[string(n.ID)].Type
		if t == nil {
			return "no type"
		}
		w := typeWriter{vars: map[any]int{}}
		q.write(&w, t)
		return w.String()
	}
	out.Types = Tree{}
	for _, m := range q.Modules {
		lines := []string{}
		for _, d := range m.Declarations {
			var parts []string
			var expr func(e *jsonNode)
			expr = func(e *jsonNode) {
				parts = append(parts, text(e))
				if e.Kind == "app" {
					for _, a := range decode[[]*jsonNode](e.Args) {
						expr(a)
					}
				}
				if e.Kind == "lambda" {
					for _, p := range decode[[]*jsonNode](e.Params) {
						parts = append(parts, p.Name+": "+text(p))
					}
				}
				if e.Opdef != nil {
					parts = append(parts, e.Opdef.Name+": "+text(e.Opdef))
					expr(e.Opdef.Expr)
				}
				if e.Expr != nil {
					expr(e.Expr)
				}
			}
			switch d.Kind {
			case "const", "var", "def":
				parts = append(parts, d.Name+": "+text(d))
			case "instance":
				parts = append(parts, "instance "+d.ProtoName)
			default:
				continue
			}
			if d.Expr != nil {
				expr(d.Expr)
			}
			for _, o := range d.Overrides {
				expr(o[1])
			}
			lines = append(lines, plain(strings.Join(parts, " ; ")))
		}
		slices.Sort(lines)
		out.Types[m.Name] = lines
	}
	return out, nil
}

// Spec is a case of types.txt or effects.txt.
type Spec struct{ Name, Text string }

// Specs reads a file with several specs. A line with --- starts one, and a line with # before it is a
// title.
func Specs(path string) ([]Spec, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var out []Spec
	for _, part := range strings.Split(string(b), "\n--- ")[1:] {
		name, text, _ := strings.Cut(part, "\n")
		text, _, _ = strings.Cut(text, "\n# ")
		out = append(out, Spec{name, strings.TrimSpace(text) + "\n"})
	}
	return out, nil
}

// TypedFiles returns the files of the suite and of the examples whose types are compared, by their names.
func TypedFiles(dir, exampleDir string) (map[string]string, error) {
	files, err := filepath.Glob(filepath.Join(exampleDir, "*.qnt"))
	if err != nil || len(files) == 0 {
		return nil, fmt.Errorf("%s has no examples: %w", exampleDir, err)
	}
	out := map[string]string{}
	for _, f := range append(files, filepath.Join(dir, "operators.qnt"), filepath.Join(dir, "models.qnt")) {
		out[filepath.Base(f)] = f
	}
	return out, nil
}
