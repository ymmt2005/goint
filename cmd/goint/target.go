package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// target has the flags that say what to check. goint verify and goint run share them.
type target struct {
	file, main, init, step string
	invariants             []string
	noInvariant            bool
	observations           []string
	// temporal are the temporal properties. Only goint verify has a flag for them.
	temporal []string

	// The rest is for goint check.

	// read is how to read a file. nil stands for os.ReadFile.
	read func(path string) ([]byte, error)
	// noObservations leaves out those of the module.
	noObservations bool
	// properties are names of invariants and of temporal properties, for which the definition says what they are. They take the place of those above.
	properties []string
}

// errNoInvariant is for an empty text, which can come from a variable of the shell that is not set. Quint checks nothing
// then.
var errNoInvariant = errors.New("there is no invariant in it. --no-invariant checks none")

// flags adds the flags. observation is the text for that flag.
func (t *target) flags(fs *flag.FlagSet, observation string) {
	fs.StringVar(&t.main, "main", "", "the `module` to check (default: the only one, or the one with the name of the file)")
	fs.StringVar(&t.init, "init", "init", "the initial `action`")
	fs.StringVar(&t.step, "step", "step", "the `action` of a step")
	invariants := func(s string) error {
		ps, err := syntax.SplitExprs("the list", s)
		if err != nil {
			return err
		}
		if len(ps) == 0 {
			return errNoInvariant
		}
		t.invariants = append(t.invariants, ps...)
		return nil
	}
	fs.Func("invariant", "`expressions` that must be true in every state, separated by commas", invariants)
	fs.Func("invariants", "the same `expressions`, separated by spaces: --invariants a b c", invariants)
	fs.BoolVar(&t.noInvariant, "no-invariant", false, "check no invariant")
	fs.Func("observation", observation, func(s string) error {
		t.observations = append(t.observations, s)
		return nil
	})
}

// set checks the flags after they are read. files are the other arguments.
func (t *target) set(files []string) error {
	switch {
	case len(files) != 1:
		return fmt.Errorf("want one file, got %d", len(files))
	case t.noInvariant && len(t.invariants) > 0:
		return errors.New("--no-invariant cannot be combined with --invariant or --invariants")
	}
	t.file = files[0]
	return nil
}

// spread writes --invariants a b as --invariants=a --invariants=b, since package flag knows only flags with one value. As in
// Quint, --invariants without a value changes nothing.
func spread(args []string) []string {
	var out []string
	list := false
	for i, a := range args {
		switch {
		case a == "--":
			return append(out, args[i:]...)
		case a == "--invariants" || a == "-invariants":
			list = true
		case list && !strings.HasPrefix(a, "-") && !strings.HasSuffix(a, ".qnt"):
			out = append(out, "--invariants="+a)
		default:
			list = false
			out = append(out, a)
		}
	}
	return out
}

// property is an expression that is checked, as the user knows it.
type property struct {
	text string
	// condition is its number in the program.
	condition int
}

func namesOf(ps []resolve.Property) []string {
	var out []string
	for _, p := range ps {
		out = append(out, p.Name)
	}
	return out
}

func texts(ps []property) string {
	var out []string
	for _, p := range ps {
		out = append(out, p.text)
	}
	return strings.Join(out, ", ")
}

// conditions returns the numbers of the conditions in the program.
func conditions(ps []property) []int {
	var out []int
	for _, p := range ps {
		out = append(out, p.condition)
	}
	return out
}

// question is a program with what to find out about it.
type question struct {
	program                            *core.Program
	invariants, observations, temporal []property
	// unchecked are the invariants that an import hides or gives a prefix.
	unchecked []string
}

// load reads the spec.
func (t *target) load() (*question, error) {
	read := t.read
	if read == nil {
		read = os.ReadFile
	}
	p, err := resolve.LoadWith(t.file, read)
	if err != nil {
		return nil, noFile(t.file, err)
	}
	m, err := p.Main(t.main)
	if err != nil {
		return nil, err
	}
	known, hidden := p.Properties(m, "invariant")
	invariants, unchecked, temporal := namesOf(known), namesOf(hidden), t.temporal
	switch {
	case len(t.properties) > 0:
		invariants, unchecked, temporal = nil, nil, nil
		for _, name := range t.properties {
			if isTemporal(m, name) {
				temporal = append(temporal, name)
			} else {
				invariants = append(invariants, name)
			}
		}
	case t.noInvariant:
		invariants, unchecked = nil, nil
	case len(t.invariants) > 0:
		invariants, unchecked = slices.DeleteFunc(slices.Clone(t.invariants), func(s string) bool { return s == "true" }), nil
	}
	if len(invariants)+len(temporal)+len(t.invariants)+len(t.observations) == 0 && !t.noInvariant {
		msg := fmt.Sprintf("the module %s has no invariant to check. --no-invariant accepts that", m.Name)
		if len(unchecked) > 0 {
			msg += ". An import hides these or gives them a prefix: " + strings.Join(unchecked, ", ")
		}
		return nil, errors.New(msg)
	}
	observations := t.observations
	if len(observations) == 0 && !t.noObservations {
		known, _ := p.Properties(m, "observation")
		observations = namesOf(known)
	}
	program, err := compile.Temporal(p, m, []string{t.init, t.step}, slices.Concat(invariants, observations), temporal)
	if err != nil {
		return nil, err
	}
	q := &question{program: program, unchecked: unchecked}
	condition := 2
	number := func(texts []string) (ps []property) {
		for _, text := range texts {
			ps = append(ps, property{text, condition})
			condition++
		}
		return ps
	}
	q.invariants, q.observations, q.temporal = number(invariants), number(observations), number(temporal)
	return q, nil
}

// isTemporal reports whether a name stands for a temporal property.
func isTemporal(m *resolve.Module, name string) bool {
	p, ok := m.Property(name)
	return ok && p.Temporal
}

// warn says which invariants were not checked.
func (q *question) warn(w io.Writer) {
	if len(q.unchecked) > 0 {
		fmt.Fprintf(w, "[warning] Not checked by these names, since an import hides them or gives them a prefix: %s\n", strings.Join(q.unchecked, ", "))
	}
}
