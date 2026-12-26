// Package ir has the flat form of a spec, which package resolve makes from the source. It can also
// read it as `quint compile --target=json` prints it.
package ir

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/syntax"
)

// Spec is one module that has the definitions of all others.
type Spec struct {
	Vars []string
	Defs []*Def
	// Assumptions must be true, or the results say nothing.
	Assumptions []Assumption
}

// Assumption is what a module assumes of its constants. Its value is that of a definition.
type Assumption struct {
	Def string
	// What says which one it is.
	What string
}

// Def is the definition of an operator or a value.
type Def struct {
	Name string `json:"name"`
	// Qualifier is pureval, puredef, val, def, action, nondet, temporal, run, invariant
	// or observation.
	Qualifier string `json:"qualifier"`
	// Expr is a lambda if the definition has parameters.
	Expr *Expr `json:"expr"`
}

// Expr is an expression.
type Expr struct {
	// Pos is the place in the source, or empty.
	Pos syntax.Pos `json:"-"`
	// Kind is name, bool, int, str, app, lambda or let.
	Kind string `json:"kind"`
	Name string `json:"name"`
	// Value is the literal of a bool, an int or a str.
	Value json.RawMessage `json:"value"`
	// Opcode and Args belong to an app.
	Opcode string  `json:"opcode"`
	Args   []*Expr `json:"args"`
	// Params belong to a lambda, and Opdef to a let. Expr is the body of either.
	Params []Param `json:"params"`
	Opdef  *Def    `json:"opdef"`
	Expr   *Expr   `json:"expr"`
}

// Bare returns a name without the number that package resolve adds after # if the name would mean
// two things in the program.
func Bare(name string) string {
	name, _, _ = strings.Cut(name, "#")
	return name
}

// Param is a parameter of a lambda.
type Param struct {
	Name string `json:"name"`
}

// ReadFile reads a file with the output of `quint compile --target=json`.
func ReadFile(path string) (*Spec, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	spec, err := Read(f)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", path, err)
	}
	return spec, nil
}

// Read reads the output of `quint compile --target=json`.
func Read(r io.Reader) (*Spec, error) {
	var file struct {
		Errors  []json.RawMessage `json:"errors"`
		Modules []struct {
			Name         string            `json:"name"`
			Declarations []json.RawMessage `json:"declarations"`
		} `json:"modules"`
	}
	b, err := io.ReadAll(r)
	if err != nil {
		return nil, err
	}
	if err := json.Unmarshal(b, &file); err != nil {
		return nil, fmt.Errorf("this is no output of quint compile: %w", err)
	}
	if len(file.Errors) > 0 {
		return nil, fmt.Errorf("quint found errors in the spec: %s", file.Errors[0])
	}
	if len(file.Modules) != 1 {
		return nil, fmt.Errorf("want one flat module, and got %d", len(file.Modules))
	}
	spec := &Spec{}
	for _, raw := range file.Modules[0].Declarations {
		var d struct {
			Kind string `json:"kind"`
			Name string `json:"name"`
		}
		if err := json.Unmarshal(raw, &d); err != nil {
			return nil, err
		}
		switch d.Kind {
		case "var":
			spec.Vars = append(spec.Vars, d.Name)
		case "def":
			def := &Def{}
			if err := json.Unmarshal(raw, def); err != nil {
				return nil, fmt.Errorf("%s: %w", d.Name, err)
			}
			if def.Expr == nil {
				return nil, fmt.Errorf("%s has no body", d.Name)
			}
			spec.Defs = append(spec.Defs, def)
		case "const":
			return nil, fmt.Errorf("the constant %s has no value. Check a module that imports this one with values", d.Name)
		case "typedef":
		case "assume":
			var a struct{ Assumption *Expr }
			if err := json.Unmarshal(raw, &a); err != nil {
				return nil, err
			}
			if a.Assumption == nil {
				return nil, fmt.Errorf("the assumption %s has no body", d.Name)
			}
			name := fmt.Sprintf("%s#%d", d.Name, len(spec.Defs))
			spec.Defs = append(spec.Defs, &Def{Name: name, Qualifier: "val", Expr: a.Assumption})
			spec.Assumptions = append(spec.Assumptions, Assumption{Def: name, What: d.Name})
		default:
			return nil, fmt.Errorf("unknown declaration %s", d.Kind)
		}
	}
	return spec, nil
}

// Find returns an error if the spec has no definition with this full name. A definition of
// the main module has its own name, and one that comes from another module has a longer one,
// as in main::module::name.
func (s *Spec) Find(name string) error {
	var similar []string
	for _, d := range s.Defs {
		if d.Name == name {
			return nil
		}
		if strings.HasSuffix(d.Name, "::"+name) && !strings.HasPrefix(d.Name, "q::") {
			similar = append(similar, d.Name)
		}
	}
	if len(similar) == 0 {
		return fmt.Errorf("the spec has no definition %s", name)
	}
	// Quint leaves out definitions that nothing uses. So even if there is only one here, the
	// name can stand for another one in the source.
	return fmt.Errorf("the spec has no definition %s. Use a full name, such as %s", name, strings.Join(similar, " or "))
}

// Given returns the full name of a definition that quint compile got with --invariant.
// The caller must know that it got exactly this name: if it got big::inv, then inv may stand
// for another definition, but Given cannot tell.
func (s *Spec) Given(name string) (string, error) {
	var found []string
	for _, full := range s.invariants() {
		if full == name || strings.HasSuffix(full, "::"+name) {
			found = append(found, full)
		}
	}
	if len(found) != 1 {
		return "", fmt.Errorf("quint compile did not get exactly one invariant with the name %s, but %q", name, found)
	}
	return found[0], nil
}

// invariants returns the full names of what quint compile got with --invariant. It puts
// them into q::inv.
func (s *Spec) invariants() []string {
	var names []string
	for _, d := range s.Defs {
		if d.Name != "q::inv" {
			continue
		}
		for _, e := range slices.Concat(d.Expr.Args, []*Expr{d.Expr}) {
			if e.Kind == "name" && !slices.Contains(names, e.Name) {
				names = append(names, e.Name)
			}
		}
	}
	return names
}
