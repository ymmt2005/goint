package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
)

// usage finds the flags in the help of a command.
var usage = regexp.MustCompile(`(?m)^ +--([\w-]+)`)

var notObserved = regexp.MustCompile(`(?m)^(.+) was not observed$`)

// verifyCalls records the results of quint verify for the calls of the suite.
func verifyCalls(quint, dir string) error {
	b, err := os.ReadFile(filepath.Join(dir, "verify.qnt"))
	if err != nil {
		return err
	}
	spec := filepath.Join(work, "verify.qnt")
	if err := os.WriteFile(spec, b, 0o600); err != nil {
		return err
	}
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	want := conformance.Verify{Quint: strings.TrimSpace(version), Calls: map[string]conformance.Outcome{}}
	help, err := output(quint, "", "verify", "--help")
	if err != nil {
		return err
	}
	want.Flags = names(usage, help)
	slices.Sort(want.Flags)
	want.Flags = slices.Compact(want.Flags)
	var g group
	var mu sync.Mutex
	for _, call := range conformance.VerifyCalls {
		g.start(func() error {
			endpoint, err := freeEndpoint()
			if err != nil {
				return err
			}
			args := append([]string{"verify", spec, "--backend=tlc", endpoint}, call...)
			out, err := output(quint, "", args...)
			if err != nil && conformance.StatusOf(err.Error()) == "" {
				// It is a mistake in the arguments, or else the server did not start.
				out, err = output(quint, "", args...)
			}
			text := out
			if err != nil {
				text = err.Error()
				if conformance.StatusOf(text) == "" {
					// Quint refuses a wrong call before this, or else there must be an answer.
					if _, noAnswer := answerOf(err); noAnswer != nil && strings.Contains(text, "Compiling to TLA+") {
						return noAnswer
					}
					fmt.Printf("%q:\n%s\n\n", call, text)
				}
			}
			o := conformance.Outcome{OK: err == nil, Status: conformance.StatusOf(text)}
			if n, err := states("", text); err == nil && (o.Status == "ok" || o.Status == "not observed") {
				o.States = n
			}
			o.Missing = strings.Join(names(notObserved, text), " ")
			mu.Lock()
			defer mu.Unlock()
			want.Calls[strings.Join(call, " ")] = o
			return nil
		})
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "verify.want.json"), want)
}
