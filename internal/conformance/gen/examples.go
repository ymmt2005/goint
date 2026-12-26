package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/suite"
)

var (
	invariantHead   = regexp.MustCompile(`(?m)^  invariant (\w+)`)
	observationHead = regexp.MustCompile(`(?m)^  observation (\w+)`)
)

// source is a file with specs.
type source struct {
	name, text string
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
	mutants := 0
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
		ir := m.Module + ".ir.json"
		g.start(func() error {
			return compile(quint, spec, m.Module, slices.Concat(src.invariants, src.observations), filepath.Join(testdata, ir))
		})
		if m.Holds() {
			out := add(conformance.Check{Name: m.Module + " holds", Source: src.name, IR: ir, Holds: src.invariants, Reached: src.observations})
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
			add(conformance.Check{Name: m.Module + " breaks " + inv, Source: src.name, IR: ir, Violated: inv})
			g.start(func() error { return expect(quint, spec, m.Module, inv, false) })
		}
		for _, inv := range m.Keeps {
			add(conformance.Check{Name: m.Module + " keeps " + inv, Source: src.name, IR: ir, Holds: []string{inv}})
			g.start(func() error { return expect(quint, spec, m.Module, inv, true) })
		}
		for _, mu := range m.Mutants {
			// The specs do not import each other, so that one file is enough.
			files, err := mu.Apply(src.name, func(name string) (string, error) {
				if name != src.name {
					return "", fmt.Errorf("%s is not the file of %s", name, m.Module)
				}
				return src.text, nil
			})
			if err != nil {
				return fmt.Errorf("the mutant %q: %w", mu.Name, err)
			}
			mutants++
			file := fmt.Sprintf("mutant%d", mutants)
			spec := filepath.Join(work, file+".qnt")
			if err := os.WriteFile(spec, []byte(files[src.name]), 0o600); err != nil {
				return err
			}
			g.start(func() error {
				return compile(quint, spec, m.Module, mu.Breaks, filepath.Join(testdata, file+".ir.json"))
			})
			for _, inv := range mu.Breaks {
				if !slices.Contains(src.invariants, inv) {
					return fmt.Errorf("goint.yaml: the mutant %q: %s has no invariant %s", mu.Name, src.name, inv)
				}
				add(conformance.Check{Name: "mutant: " + mu.Name + " breaks " + inv, Source: src.name, IR: file + ".ir.json", Violated: inv})
				g.start(func() error { return expect(quint, spec, m.Module, inv, false) })
			}
		}
	}
	if err := g.wait(); err != nil {
		return err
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
		b, err := os.ReadFile(f)
		if err != nil {
			return nil, nil, err
		}
		s := &source{name: filepath.Base(f), text: string(b)}
		s.invariants = names(invariantHead, s.text)
		s.observations = names(observationHead, s.text)
		sources[s.name] = s
		for _, m := range names(moduleHead, s.text) {
			home[m] = s.name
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
