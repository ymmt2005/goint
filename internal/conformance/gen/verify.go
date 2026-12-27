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

// prepare copies a spec of the suite to the directory for Quint, and returns the version of Quint and the flags of a command.
func prepare(quint, file, command string) (spec, version string, all []string, err error) {
	b, err := os.ReadFile(file)
	if err != nil {
		return "", "", nil, err
	}
	spec = filepath.Join(work, filepath.Base(file))
	if err := os.WriteFile(spec, b, 0o600); err != nil {
		return "", "", nil, err
	}
	if version, err = output(quint, "", "--version"); err != nil {
		return "", "", nil, err
	}
	if all, err = flagsOf(quint, command); err != nil {
		return "", "", nil, err
	}
	return spec, strings.TrimSpace(version), all, nil
}

// flagsOf returns the flags of a command of Quint, in order.
func flagsOf(quint, command string) ([]string, error) {
	help, err := output(quint, "", command, "--help")
	if err != nil {
		return nil, err
	}
	all := names(usage, help)
	slices.Sort(all)
	return slices.Compact(all), nil
}

var notObserved = regexp.MustCompile(`(?m)^(.+) was not observed$`)

// verifyCalls records the results of quint verify for the calls of the suite.
func verifyCalls(quint, dir string) error {
	spec, version, flags, err := prepare(quint, filepath.Join(dir, "verify.qnt"), "verify")
	if err != nil {
		return err
	}
	want := conformance.Verify{Quint: version, Flags: flags, Calls: map[string]conformance.Outcome{}}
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
