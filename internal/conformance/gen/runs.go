package main

import (
	"fmt"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
)

var (
	runStatus   = regexp.MustCompile(`(?m)^\[(ok|warning|violation|observed|not observed|error)\] `)
	runViolated = regexp.MustCompile(`(?m)^  ❌ (.+)$`)
	runMissing  = regexp.MustCompile(`(?m)^(.+) was observed in 0 trace`)
	runLength   = regexp.MustCompile(`(?m)^Trace length statistics: max=(\d+), min=(\d+)`)
)

// runCalls records the results of quint run for the calls of the suite.
func runCalls(quint, dir string) error {
	spec, version, flags, err := prepare(quint, filepath.Join(dir, "verify.qnt"), "run")
	if err != nil {
		return err
	}
	want := conformance.Run{Quint: version, Flags: flags, Calls: map[string]map[string]conformance.RunOutcome{}}
	var g group
	var mu sync.Mutex
	for _, call := range conformance.RunCalls {
		name := strings.Join(call, " ")
		outcomes := map[string]conformance.RunOutcome{}
		want.Calls[name] = outcomes
		for _, backend := range backends {
			g.start(func() error {
				args := append([]string{"run", spec, "--backend=" + backend}, call...)
				if !strings.Contains(name, "--max-samples") {
					args = append(args, "--max-samples=1000")
				}
				text, err := output(quint, "", args...)
				o := conformance.RunOutcome{OK: err == nil}
				if err != nil {
					text = err.Error()
				}
				if m := runStatus.FindStringSubmatch(text); m != nil {
					o.Status = map[string]string{"warning": "ok", "error": "failure"}[m[1]]
					if o.Status == "" {
						o.Status = m[1]
					}
				}
				if o.Status == "" {
					fmt.Printf("%q %s:\n%.300s\n\n", call, backend, text)
				}
				o.Violated = strings.Join(names(runViolated, text), " ")
				if m := runLength.FindStringSubmatch(text); m != nil && o.Status == "ok" {
					o.Longest, _ = strconv.Atoi(m[1])
					o.Shortest, _ = strconv.Atoi(m[2])
					o.Longest, o.Shortest = o.Longest-1, o.Shortest-1
					o.Missing = strings.Join(names(runMissing, text), " ")
				}
				mu.Lock()
				defer mu.Unlock()
				outcomes[backend] = o
				return nil
			})
		}
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "run.want.json"), want)
}
