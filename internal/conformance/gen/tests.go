package main

import (
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
)

var (
	// testStatus finds the line of a test, and testError the code of its mistake.
	testStatus = regexp.MustCompile(`(?m)^    (?:ok|\d+\)) (\S+) (passed|failed) `)
	testError  = regexp.MustCompile(`(?m)^  \d+\) (\S+):\n +(?i:error):? \[(QNT\d+)\]`)
)

// noTests is what quint test says about a module without tests.
var noTests = regexp.MustCompile(`(?m)^error: no tests matched`)

// runTests records the results of quint test for the modules of the suite.
func runTests(quint, dir string) error {
	spec, version, flags, err := prepare(quint, filepath.Join(dir, "tests.qnt"), "test")
	if err != nil {
		return err
	}
	want := conformance.Tests{Quint: version, Flags: flags, Modules: map[string]conformance.Results{}}
	var g group
	var mu sync.Mutex
	for module, samples := range conformance.TestModules {
		results := conformance.Results{}
		want.Modules[module] = results
		for _, backend := range backends {
			g.start(func() error {
				return recordTests(results, &mu, quint, spec, module, backend, samples)
			})
		}
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "tests.want.json"), want)
}

// upstreamTests records the results of quint test for the examples of Quint.
func upstreamTests(quint, dir string) error {
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	want := conformance.Upstream{Quint: strings.TrimSpace(version), Files: map[string]map[string]conformance.Results{}}
	root := filepath.Join(dir, conformance.UpstreamDir)
	var g group
	var mu sync.Mutex
	err = filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil || filepath.Ext(path) != ".qnt" {
			return err
		}
		b, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		file, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		modules := map[string]conformance.Results{}
		want.Files[filepath.ToSlash(file)] = modules
		for _, module := range names(regexp.MustCompile(`(?m)^ *module (\w+)`), string(b)) {
			results := conformance.Results{}
			modules[module] = results
			for _, backend := range backends {
				g.start(func() error {
					return recordTests(results, &mu, quint, path, module, backend, conformance.UpstreamSamples)
				})
			}
		}
		return nil
	})
	if err := errors.Join(err, g.wait()); err != nil {
		return err
	}
	for file, modules := range want.Files {
		maps.DeleteFunc(modules, func(_ string, r conformance.Results) bool { return len(r) == 0 })
		if len(modules) == 0 {
			delete(want.Files, file)
		}
	}
	return write(filepath.Join(dir, "testdata", "upstream.want.json"), want)
}

// recordTests adds the results of the tests of a module. There are none if it has no tests.
func recordTests(results conformance.Results, mu *sync.Mutex, quint, spec, module, backend, samples string) error {
	text, err := output(quint, "", "test", spec, "--main="+module, "--backend="+backend, "--max-samples="+samples)
	if err != nil {
		text = err.Error()
	}
	codes := map[string]string{}
	for _, m := range testError.FindAllStringSubmatch(text, -1) {
		codes[m[1]] = m[2]
	}
	found := testStatus.FindAllStringSubmatch(text, -1)
	if len(found) == 0 && !noTests.MatchString(text) {
		return errors.Join(fmt.Errorf("%s: %s runs no tests", module, backend), err)
	}
	mu.Lock()
	defer mu.Unlock()
	for _, m := range found {
		name, r := m[1], conformance.TestResult{Passed: m[2] == "passed", Error: codes[m[1]]}
		if r.Error == "QNT516" {
			r.Error = "crash"
		}
		if !r.Passed && r.Error == "" {
			return fmt.Errorf("%s: %s does not say why %s failed", module, backend, name)
		}
		if results[name] == nil {
			results[name] = map[string]conformance.TestResult{}
		}
		results[name][backend] = r
	}
	return nil
}

var noInvariant = regexp.MustCompile(`invariant to check|no invariant`)

// exampleRuns records what quint run gives for the examples of Quint.
func exampleRuns(quint, dir string) error {
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	want := conformance.ExampleRuns{Quint: strings.TrimSpace(version), Files: map[string]map[string]string{}}
	root := filepath.Join(dir, conformance.UpstreamDir)
	var g group
	var mu sync.Mutex
	err = filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil || filepath.Ext(path) != ".qnt" {
			return err
		}
		file, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		file = filepath.ToSlash(file)
		results := map[string]string{}
		want.Files[file] = results
		for _, backend := range backends {
			g.start(func() error {
				args := append([]string{"run", path, "--backend=" + backend, "--max-samples=" + conformance.ExampleSamples}, conformance.ExampleFlags[file]...)
				text, err := output(quint, "", args...)
				if err != nil && noInvariant.MatchString(err.Error()) {
					text, err = output(quint, "", append(args, "--no-invariant")...)
				}
				if err != nil {
					text = err.Error()
				}
				status := ""
				if m := runStatus.FindStringSubmatch(text); m != nil {
					status = map[string]string{"warning": "ok", "error": "failure"}[m[1]]
					if status == "" {
						status = m[1]
					}
				}
				if status == "" && !strings.Contains(text, "error:") {
					status = "endless"
				}
				if strings.Contains(text, "Runtime error") {
					status = "failure"
				}
				mu.Lock()
				defer mu.Unlock()
				results[backend] = status
				return nil
			})
		}
		return nil
	})
	if err := errors.Join(err, g.wait()); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "quint-examples.want.json"), want)
}
