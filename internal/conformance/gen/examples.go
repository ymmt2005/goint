package main

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/conformance"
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
	list, err := os.ReadFile(filepath.Join(dir, "checks.txt"))
	if err != nil {
		return err
	}
	checks, err := parseChecks(string(list))
	if err != nil {
		return err
	}
	if list, err = os.ReadFile(filepath.Join(dir, "mutants.txt")); err != nil {
		return err
	}
	mutants, err := parseMutants(string(list))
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

	want.Checks = make([]conformance.Check, len(checks)+len(mutants))
	compiled := map[string]bool{}
	for i, c := range checks {
		src := sources[home[c.module]]
		if src == nil {
			return fmt.Errorf("checks.txt: no file has the module %s", c.module)
		}
		spec := filepath.Join(dir, src.name)
		out := &want.Checks[i]
		*out = conformance.Check{Name: c.module + " " + c.want, Source: src.name, IR: c.module + ".ir.json"}
		if !compiled[c.module] {
			compiled[c.module] = true
			g.start(func() error {
				return compile(quint, spec, c.module, slices.Concat(src.invariants, src.observations), filepath.Join(testdata, c.module+".ir.json"))
			})
		}
		if c.want == "holds" {
			out.Holds, out.Reached = src.invariants, src.observations
			g.start(func() error {
				log, err := verify(quint, spec, c.module, "--search-observations")
				if err != nil {
					return err
				}
				if strings.Contains(log, "was not observed") {
					return fmt.Errorf("%s: TLC does not reach every observation:\n%s", c.module, log)
				}
				out.States, err = states(c.module, log)
				return err
			})
			continue
		}
		inv, holds := c.want[1:], c.want[0] == '+'
		if !slices.Contains(src.invariants, inv) {
			return fmt.Errorf("checks.txt: %s has no invariant %s", src.name, inv)
		}
		if holds {
			out.Holds = []string{inv}
		} else {
			out.Violated = inv
		}
		g.start(func() error { return expect(quint, spec, c.module, inv, holds) })
	}
	for i, m := range mutants {
		src := sources[home[m.module]]
		if src == nil || !slices.Contains(src.invariants, m.breaks) {
			return fmt.Errorf("mutants.txt: %s: there is no module %s with the invariant %s", m.name, m.module, m.breaks)
		}
		text, err := m.apply(src.text)
		if err != nil {
			return err
		}
		file := fmt.Sprintf("mutant%d", i+1)
		spec := filepath.Join(work, file+".qnt")
		if err := os.WriteFile(spec, []byte(text), 0o600); err != nil {
			return err
		}
		want.Checks[len(checks)+i] = conformance.Check{
			Name: "mutant: " + m.name, Source: src.name, IR: file + ".ir.json", Violated: m.breaks,
		}
		g.start(func() error {
			return compile(quint, spec, m.module, []string{m.breaks}, filepath.Join(testdata, file+".ir.json"))
		})
		g.start(func() error { return expect(quint, spec, m.module, m.breaks, false) })
	}
	if err := g.wait(); err != nil {
		return err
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

// expectation is a line of checks.txt.
type expectation struct{ module, want string }

func parseChecks(text string) ([]expectation, error) {
	var out []expectation
	for line := range strings.Lines(text) {
		line, _, _ = strings.Cut(line, "#")
		f := strings.Fields(line)
		if len(f) == 0 {
			continue
		}
		if len(f) != 2 || f[1] != "holds" && !strings.HasPrefix(f[1], "+") && !strings.HasPrefix(f[1], "-") {
			return nil, fmt.Errorf("checks.txt: cannot read %q", strings.TrimSpace(line))
		}
		out = append(out, expectation{f[0], f[1]})
	}
	return out, nil
}

// mutant is a change of a spec that must break an invariant.
type mutant struct {
	name, module, breaks string
	changes              []change
}

type change struct{ from, to string }

// parseMutants reads mutants.txt. An empty line ends a mutant.
func parseMutants(text string) ([]mutant, error) {
	var out []mutant
	var m mutant
	end := func() error {
		if m.name == "" && m.module == "" && m.breaks == "" && m.changes == nil {
			return nil
		}
		if m.name == "" || m.module == "" || m.breaks == "" || m.changes == nil ||
			slices.ContainsFunc(m.changes, func(c change) bool { return c.to == "" }) {
			return fmt.Errorf("mutants.txt: the mutant %q is not complete", m.name)
		}
		out = append(out, m)
		m = mutant{}
		return nil
	}
	for line := range strings.Lines(text) {
		line = strings.TrimSpace(line)
		key, rest, _ := strings.Cut(line, " ")
		rest = strings.TrimSpace(rest)
		var err error
		switch key {
		case "":
			err = end()
		case "mutant":
			m.name = rest
		case "module":
			m.module = rest
		case "breaks":
			m.breaks = rest
		case "-":
			m.changes = append(m.changes, change{from: rest})
		case "+":
			if len(m.changes) == 0 || m.changes[len(m.changes)-1].to != "" {
				return nil, fmt.Errorf("mutants.txt: %q does not follow a line with -", line)
			}
			m.changes[len(m.changes)-1].to = rest
		default:
			if key[0] != '#' {
				err = fmt.Errorf("mutants.txt: cannot read %q", line)
			}
		}
		if err != nil {
			return nil, err
		}
	}
	return out, end()
}

// apply returns the text of the mutant.
func (m mutant) apply(text string) (string, error) {
	var errs []error
	for _, c := range m.changes {
		if n := strings.Count(text, c.from); n != 1 {
			errs = append(errs, fmt.Errorf("mutants.txt: %s: %q occurs %d times, want 1", m.name, c.from, n))
		}
		text = strings.Replace(text, c.from, c.to, 1)
	}
	return text, errors.Join(errs...)
}
