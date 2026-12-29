package main

import (
	_ "embed"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/specgen"
)

//go:embed library.js
var library string

// randomSpecs records what Quint and TLC answer about random specs. Without a kind, it records all. The first batch has the number first, and with
// another one than 0 the test compares goint on specs that it never saw.
func randomSpecs(quint, dir, kind string, first int) error {
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	path := filepath.Join(dir, "testdata", "random.want.json")
	want := conformance.Random{Quint: strings.TrimSpace(version), Batches: map[conformance.RandomKind]map[int]conformance.RandomAnswers{}}
	if b, err := os.ReadFile(path); err == nil && kind != "" {
		if err := json.Unmarshal(b, &want); err != nil {
			return err
		}
		want.Quint = strings.TrimSpace(version)
	}
	if err := os.WriteFile(filepath.Join(work, "library.js"), []byte(library), 0o600); err != nil {
		return err
	}
	var g group
	var mu sync.Mutex
	for k, n := range conformance.RandomBatches() {
		if kind != "" && kind != string(k) {
			continue
		}
		batches := map[int]conformance.RandomAnswers{}
		want.Batches[k] = batches
		start := first
		if k == conformance.RandomPairs {
			// There are no others.
			start = 0
		}
		for i := start; i < start+n; i++ {
			g.start(func() error {
				b := conformance.NewRandomBatch(k, i)
				answers, err := randomAnswers(quint, k, fmt.Sprintf("%s%d", k, i), b)
				if err != nil {
					return fmt.Errorf("%s %d: %w", k, i, err)
				}
				mu.Lock()
				defer mu.Unlock()
				batches[i] = conformance.RandomAnswers{Specs: b.Hash(), Answers: answers}
				return nil
			})
		}
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(path, want)
}

// randomAnswers asks Quint about a batch.
func randomAnswers(quint string, kind conformance.RandomKind, name string, b *conformance.RandomBatch) ([]string, error) {
	dir := filepath.Join(work, name)
	if b.Temporal != nil {
		return askTemporal(quint, dir, b.Temporal)
	}
	files := map[string]string{}
	switch {
	case b.Values != nil:
		files["main.qnt"] = b.Values.Text
	case b.Model != nil:
		files = b.Model.Files
	}
	var texts []string
	for i, t := range b.Texts {
		file := fmt.Sprintf("text%d.qnt", i)
		files[file] = t
		texts = append(texts, filepath.Join(dir, file))
	}
	if err := os.Mkdir(dir, 0o700); err != nil {
		return nil, err
	}
	for file, text := range files {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0o600); err != nil {
			return nil, err
		}
	}
	spec := filepath.Join(dir, "main.qnt")
	switch kind {
	case conformance.RandomSentences, conformance.RandomDamaged:
		return askLibrary(quint, "parse", texts)
	case conformance.RandomChanged:
		return askLibrary(quint, "typecheck", texts)
	case conformance.RandomTests:
		return askTests(quint, spec, b.Model)
	case conformance.RandomModels:
		return askTLC(quint, spec, b.Model)
	}
	// Quint refuses some correct specs, so that there are no answers about them.
	if accepted, err := askLibrary(quint, "typecheck", []string{spec}); err != nil || accepted[0] == conformance.Refused {
		return nil, err
	}
	results, err := repl(quint, spec, "main", backends[0], b.Values.Names)
	if err != nil {
		return nil, err
	}
	var out []string
	for _, n := range b.Values.Names {
		switch r := results[n]; r.Error {
		case "":
			out = append(out, conformance.Hash(r.Value))
		case crash:
			return nil, fmt.Errorf("%s ends the REPL", n)
		default:
			out = append(out, r.Error)
		}
	}
	return out, nil
}

func askLibrary(quint, what string, files []string) ([]string, error) {
	program, err := filepath.EvalSymlinks(quint)
	if err != nil {
		return nil, err
	}
	dist := filepath.Dir(filepath.Dir(program))
	cmd := exec.CommandContext(interrupted, "node", append([]string{filepath.Join(work, "library.js"), dist, what}, files...)...)
	cmd.Stderr = os.Stderr
	b, err := cmd.Output()
	if err != nil {
		return nil, err
	}
	var out []string
	for line := range strings.Lines(string(b)) {
		var r struct{ OK bool }
		if err := json.Unmarshal([]byte(line), &r); err != nil {
			return nil, err
		}
		switch {
		case !r.OK:
			out = append(out, conformance.Refused)
		case what == "typecheck":
			out = append(out, conformance.Accepted)
		default:
			tree, err := conformance.TreeOfQuint([]byte(line))
			if err != nil {
				return nil, err
			}
			out = append(out, conformance.HashTree(tree))
		}
	}
	if len(out) != len(files) {
		return nil, fmt.Errorf("%d answers for %d files", len(out), len(files))
	}
	return out, nil
}

func askTests(quint, spec string, m *specgen.Model) ([]string, error) {
	results := conformance.Results{}
	if err := recordTests(results, new(sync.Mutex), quint, spec, "main", backends[0], "1"); err != nil {
		return nil, err
	}
	var out []string
	for _, t := range m.Tests {
		// If main has another name for a test of an instance, Quint also lists that one, with a longer name.
		best := ""
		for n := range results {
			if (n == t || strings.HasSuffix(n, "::"+t)) && (best == "" || len(n) < len(best)) {
				best = n
			}
		}
		switch r, ok := results[best][backends[0]]; {
		case !ok:
			return nil, fmt.Errorf("quint test does not run %s", t)
		case r.Passed:
			out = append(out, conformance.Passed)
		default:
			out = append(out, r.Error)
		}
	}
	return out, nil
}

// noTranslation is what Quint says about correct models that do not get to TLC: it finds no common effect for an operator and a value if one of
// them reads the state, and it has no generic operators in TLA+.
var noTranslation = regexp.MustCompile(`Trying to infer effect for|while parsing in Apalache:\s+'Input was not a valid representation of the QuintIR: Conversion failed`)

// askTLC returns no answers if there is no translation to TLA+.
func askTLC(quint, spec string, m *specgen.Model) ([]string, error) {
	out, err := askTLCAll(quint, spec, m)
	if err != nil && noTranslation.MatchString(err.Error()) {
		return nil, nil
	}
	return out, err
}

func askTLCAll(quint, spec string, m *specgen.Model) ([]string, error) {
	log, err := verify(quint, spec, "main", "--invariant=true")
	if err != nil {
		return nil, err
	}
	n, err := states(spec, log)
	if err != nil {
		return nil, err
	}
	out := []string{strconv.Itoa(n)}
	for _, inv := range m.Invariants {
		holds, err := holdsInTLC(quint, spec, "main", inv)
		if err != nil {
			return nil, err
		}
		out = append(out, map[bool]string{true: conformance.Holds, false: conformance.Violated}[holds])
	}
	return out, nil
}
