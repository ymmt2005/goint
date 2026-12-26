package conformance

import (
	"encoding/json"
	"fmt"
	"os"
	"regexp"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// Syntax is what quint parse makes of source text.
type Syntax struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Trees has the modules of each file.
	Trees map[string]Tree `json:"trees"`
	// Refused has the texts of refused.txt, with the codes of all mistakes in the syntax that
	// Quint finds, in order. A text without a mistake has none.
	Refused map[string][]string `json:"refused"`
}

// Tree has the declarations of each module as text, one on each line. Quint sorts the
// declarations, so their order does not count.
type Tree map[string][]string

// TreeOf writes what goint reads.
func TreeOf(ms []*syntax.Module) Tree {
	out := Tree{}
	for _, m := range ms {
		lines := []string{}
		for _, d := range m.Decls {
			lines = append(lines, plain(declText(d)))
		}
		slices.Sort(lines)
		out[m.Name] = lines
	}
	return out
}

// freshNames are the names that each side makes up.
var freshNames = regexp.MustCompile(`quintDestructTemp\d+|quintTupledLambdaParam\d+|pattern \d+|tuple \d+`)

func plain(s string) string { return freshNames.ReplaceAllString(s, "FRESH") }

func declText(d *syntax.Decl) string {
	switch d.Kind {
	case syntax.Const, syntax.Var:
		return fmt.Sprintf("%s %s: %s", d.Kind, d.Name, typeText(d.Type))
	case syntax.Assume:
		return fmt.Sprintf("assume %s %s", d.Name, exprText(d.Expr))
	case syntax.TypeDef:
		return fmt.Sprintf("typedef %s%v %s", d.Name, d.TypeParams, typeText(d.Type))
	case syntax.OpDef:
		return fmt.Sprintf("%s %s: %s = %s", d.Qualifier, d.Name, typeText(d.Type), exprText(d.Expr))
	case syntax.Instance:
		var os []string
		for _, o := range d.Overrides {
			os = append(os, o.Name+"="+exprText(o.Expr))
		}
		return fmt.Sprintf("instance %s %v as %q from %q", d.Module, os, d.As, d.From)
	}
	return fmt.Sprintf("%s %s.%s as %q from %q", d.Kind, d.Module, d.Member, d.As, d.From)
}

func exprText(e *syntax.Expr) string {
	switch e.Kind {
	case syntax.Name:
		return e.Name
	case syntax.Bool:
		return fmt.Sprint(e.Bool)
	case syntax.Int:
		return e.Int.String()
	case syntax.Str:
		return fmt.Sprintf("%q", e.Name)
	case syntax.App:
		var as []string
		for _, a := range e.Args {
			as = append(as, exprText(a))
		}
		return fmt.Sprintf("%s(%s)", e.Name, strings.Join(as, ", "))
	case syntax.Lambda:
		var ps []string
		for _, p := range e.Params {
			ps = append(ps, p.Name+": "+typeText(p.Type))
		}
		return fmt.Sprintf("(%s %v => %s)", e.Qualifier, ps, exprText(e.Body))
	}
	return fmt.Sprintf("{%s; %s}", declText(e.Def), exprText(e.Body))
}

func typeText(t *syntax.Type) string {
	if t == nil {
		return "-"
	}
	var as []string
	for _, a := range t.Args {
		as = append(as, typeText(a))
	}
	for _, f := range t.Fields {
		as = append(as, f.Name+": "+typeText(f.Type))
	}
	return fmt.Sprintf("%s:%s%v|%s", t.Kind, t.Name, as, t.Rest)
}

// jsonNode is any object in the output of Quint.
type jsonNode struct {
	Kind, Name, Qualifier, Opcode, DefName, ProtoName, QualifiedName, FromSource string

	ID                          json.RawMessage
	Value                       json.RawMessage
	Args, Params                json.RawMessage
	Opdef, TypeAnnotation, Type *jsonNode
	Elem, Arg, Res, Ctor        *jsonNode
	Assumption, Expr, Other     *jsonNode
	Overrides                   [][2]*jsonNode
	Fields                      json.RawMessage
	Declarations                []*jsonNode
	FieldName                   string
	FieldType                   *jsonNode
}

func decode[T any](raw json.RawMessage) (v T) {
	if len(raw) > 0 {
		if err := json.Unmarshal(raw, &v); err != nil {
			panic(err)
		}
	}
	return v
}

// TreeOfQuint writes the output of quint parse.
func TreeOfQuint(output []byte) (Tree, error) {
	var file struct{ Modules []*jsonNode }
	if err := json.Unmarshal(output, &file); err != nil {
		return nil, err
	}
	out := Tree{}
	for _, m := range file.Modules {
		lines := []string{}
		for _, d := range m.Declarations {
			lines = append(lines, plain(d.decl()))
		}
		slices.Sort(lines)
		out[m.Name] = lines
	}
	return out, nil
}

func (n *jsonNode) decl() string {
	switch n.Kind {
	case "const", "var":
		return fmt.Sprintf("%s %s: %s", n.Kind, n.Name, n.TypeAnnotation.typ())
	case "assume":
		return fmt.Sprintf("assume %s %s", n.Name, n.Assumption.expr())
	case "typedef":
		return fmt.Sprintf("typedef %s%v %s", n.Name, decode[[]string](n.Params), n.Type.typ())
	case "def":
		return fmt.Sprintf("%s %s: %s = %s", n.Qualifier, n.Name, n.TypeAnnotation.typ(), n.Expr.expr())
	case "instance":
		var os []string
		for _, o := range n.Overrides {
			os = append(os, o[0].Name+"="+o[1].expr())
		}
		return fmt.Sprintf("instance %s %v as %q from %q", n.ProtoName, os, n.QualifiedName, n.FromSource)
	}
	return fmt.Sprintf("%s %s.%s as %q from %q", n.Kind, n.ProtoName, n.DefName, n.QualifiedName, n.FromSource)
}

func (n *jsonNode) expr() string {
	switch n.Kind {
	case "name":
		return n.Name
	case "bool", "int":
		return string(n.Value)
	case "str":
		return fmt.Sprintf("%q", decode[string](n.Value))
	case "app":
		var as []string
		for _, a := range decode[[]*jsonNode](n.Args) {
			as = append(as, a.expr())
		}
		return fmt.Sprintf("%s(%s)", n.Opcode, strings.Join(as, ", "))
	case "lambda":
		var ps []string
		for _, p := range decode[[]*jsonNode](n.Params) {
			ps = append(ps, p.Name+": "+p.TypeAnnotation.typ())
		}
		return fmt.Sprintf("(%s %v => %s)", n.Qualifier, ps, n.Expr.expr())
	case "let":
		return fmt.Sprintf("{%s; %s}", n.Opdef.decl(), n.Expr.expr())
	}
	return "unknown expression " + n.Kind
}

func (n *jsonNode) typ() string {
	if n == nil {
		return "-"
	}
	var as []string
	add := func(ts ...*jsonNode) {
		for _, t := range ts {
			as = append(as, t.typ())
		}
	}
	kind, name, rest := n.Kind, n.Name, ""
	switch n.Kind {
	case "set", "list":
		add(n.Elem)
	case "fun":
		add(n.Arg, n.Res)
	case "oper":
		add(decode[[]*jsonNode](n.Args)...)
		add(n.Res)
	case "app":
		name = n.Ctor.Name
		add(decode[[]*jsonNode](n.Args)...)
	case "tup", "rec", "sum":
		row := decode[jsonNode](n.Fields)
		if row.Kind == "row" {
			for _, f := range decode[[]*jsonNode](row.Fields) {
				if n.Kind == "tup" {
					add(f.FieldType)
				} else {
					as = append(as, f.FieldName+": "+f.FieldType.typ())
				}
			}
			if row.Other != nil && row.Other.Kind == "var" {
				rest = row.Other.Name
			}
		}
	}
	return fmt.Sprintf("%s:%s%v|%s", kind, name, as, rest)
}

// RefusedTexts reads a file with a module on each line.
func RefusedTexts(path string) ([]string, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var out []string
	for l := range strings.Lines(string(b)) {
		if l = strings.TrimSpace(l); l != "" {
			out = append(out, l)
		}
	}
	return out, nil
}
