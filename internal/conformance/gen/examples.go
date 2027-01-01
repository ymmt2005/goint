package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/paths"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/suite"
	"github.com/ymmt2005/goint/internal/syntax"
)

var (
	invariantHead   = regexp.MustCompile(`(?m)^  invariant (\w+)`)
	observationHead = regexp.MustCompile(`(?m)^  observation (\w+)`)
)

// source is a file with specs.
type source struct {
	name    string
	mutants []*mutant.Mutant
	// invariants and observations are all that the file defines.
	invariants, observations []string
}

// examples records the checks and the mutants of a directory with specs. TLC must agree with
// what the lists there say, or else this fails.
func examples(quint, dir string) error {
	sources, home, err := readSources(dir)
	if err != nil {
		return err
	}
	list, err := suite.Read(filepath.Join(dir, "goint.yaml"))
	if err != nil {
		return err
	}

	testdata := filepath.Join(dir, "testdata")
	if err := os.MkdirAll(testdata, 0o755); err != nil {
		return err
	}
	var g group
	want := conformance.Examples{Sources: map[string]string{}}
	if want.Quint, err = output(quint, "", "--version"); err != nil {
		return err
	}
	want.Quint = strings.TrimSpace(want.Quint)
	if want.Sources, err = conformance.HashSources(dir); err != nil {
		return err
	}

	// The checks are pointers until all are there, since each goroutine sets its own.
	var checks []*conformance.Check
	add := func(c conformance.Check) *conformance.Check {
		checks = append(checks, &c)
		return &c
	}
	// Each mutant must have exactly one model.
	models := map[*mutant.Mutant]int{}
	mutants := 0
	var numbers paths.Numbers
	for _, m := range list.Models {
		src := sources[home[m.Module]]
		if src == nil {
			return fmt.Errorf("goint.yaml: no file has the module %s", m.Module)
		}
		for _, inv := range slices.Concat(m.Breaks, m.Keeps) {
			if !slices.Contains(src.invariants, inv) {
				return fmt.Errorf("goint.yaml: %s has no invariant %s", src.name, inv)
			}
		}
		spec := filepath.Join(dir, src.name)
		if m.Holds() {
			out := add(conformance.Check{Name: m.Module + " holds", Source: src.name, Module: m.Module, Holds: src.invariants, Reached: src.observations})
			g.start(func() error {
				log, err := verify(quint, spec, m.Module, "--search-observations")
				if err != nil {
					return err
				}
				if strings.Contains(log, "was not observed") {
					return fmt.Errorf("%s: TLC does not reach every observation:\n%s", m.Module, log)
				}
				out.States, err = states(m.Module, log)
				return err
			})
		}
		for _, inv := range m.Breaks {
			add(conformance.Check{Name: m.Module + " breaks " + inv, Source: src.name, Module: m.Module, Violated: inv})
			g.start(func() error { return expect(quint, spec, m.Module, inv, false) })
		}
		for _, inv := range m.Keeps {
			add(conformance.Check{Name: m.Module + " keeps " + inv, Source: src.name, Module: m.Module, Holds: []string{inv}})
			g.start(func() error { return expect(quint, spec, m.Module, inv, true) })
		}
		for _, mu := range src.mutants {
			// goint check refuses a mutant that several models could check.
			if !m.Holds() {
				continue
			}
			program, err := resolve.Load(spec)
			if err != nil {
				return err
			}
			main, err := program.Main(m.Module)
			if err != nil {
				return err
			}
			if !mu.For(program, main, &numbers) || mu.Missing(main) != "" {
				continue
			}
			mutants++
			models[mu]++
			file := fmt.Sprintf("mutant%d", mutants)
			spec := filepath.Join(work, file+".qnt")
			if err := os.WriteFile(spec, []byte(mu.Source()), 0o600); err != nil {
				return err
			}
			for _, inv := range mu.Breaks {
				if !slices.Contains(src.invariants, inv) {
					return fmt.Errorf("%v: the mutant %q: the file has no invariant %s", mu.Pos, mu.Name, inv)
				}
				add(conformance.Check{Name: "mutant: " + mu.Name + " breaks " + inv, Source: src.name, Module: m.Module, Mutant: mu.Name, Violated: inv})
				g.start(func() error { return expect(quint, spec, m.Module, inv, false) })
			}
		}
	}
	if err := g.wait(); err != nil {
		return err
	}
	for _, s := range sources {
		for _, mu := range s.mutants {
			if models[mu] != 1 {
				return fmt.Errorf("%v: the mutant %q has %d models, want 1. goint check says more", mu.Pos, mu.Name, models[mu])
			}
		}
	}
	for _, c := range checks {
		want.Checks = append(want.Checks, *c)
	}
	return write(filepath.Join(testdata, "want.json"), want)
}

// expect fails if TLC does not agree about an invariant.
func expect(quint, spec, module, invariant string, holds bool) error {
	got, err := holdsInTLC(quint, spec, module, invariant)
	if err == nil && got != holds {
		err = fmt.Errorf("%s: %s holds in TLC: %v, want %v", module, invariant, got, holds)
	}
	return err
}

// readSources reads the specs of a directory. home has the name of the file of each module.
func readSources(dir string) (sources map[string]*source, home map[string]string, err error) {
	files, err := filepath.Glob(filepath.Join(dir, "*.qnt"))
	if err != nil {
		return nil, nil, err
	}
	sources, home = map[string]*source{}, map[string]string{}
	for _, f := range files {
		file, err := syntax.ParseFile(f)
		if err != nil {
			return nil, nil, err
		}
		s := &source{name: filepath.Base(f)}
		if s.mutants, err = mutant.Read(file); err != nil {
			return nil, nil, err
		}
		s.invariants = names(invariantHead, file.Src)
		s.observations = names(observationHead, file.Src)
		sources[s.name] = s
		for _, m := range file.Modules {
			home[m.Name] = s.name
		}
	}
	return sources, home, nil
}

// names returns the first group of each match.
func names(re *regexp.Regexp, text string) []string {
	var out []string
	for _, m := range re.FindAllStringSubmatch(text, -1) {
		out = append(out, m[1])
	}
	return out
}
