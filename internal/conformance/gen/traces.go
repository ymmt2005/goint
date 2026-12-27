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

var message = regexp.MustCompile(`(?m)^> (.*)$`)

// traces records the messages and the traces of the tests in traces.qnt.
func traces(quint, dir string) error {
	spec, version, _, err := prepare(quint, filepath.Join(dir, "traces.qnt"), "test")
	if err != nil {
		return err
	}
	b, err := os.ReadFile(spec)
	if err != nil {
		return err
	}
	want := conformance.Traces{Quint: version, Tests: map[string]*conformance.TraceOf{}}
	var g group
	var mu sync.Mutex
	for _, name := range names(regexp.MustCompile(`(?m)^ *run (\w+)`), string(b)) {
		g.start(func() error {
			// A test that fails has its result in the error.
			run := func(backend string, more ...string) (string, error) {
				out, err := output(quint, "", append([]string{"test", spec, "--main=traces", "--max-samples=1", "--match=^" + name + "$", "--backend=" + backend}, more...)...)
				if err != nil {
					out = err.Error()
				}
				if !strings.Contains(out, name+" passed") && !strings.Contains(out, name+" failed") {
					return "", fmt.Errorf("%s: %s does not run it: %s", name, backend, out)
				}
				return out, nil
			}
			out, err := run("typescript")
			if err != nil {
				return err
			}
			t := &conformance.TraceOf{Messages: names(message, out)}
			file := filepath.Join(work, name+".itf.json")
			if _, err := run("rust", "--out-itf="+file); err != nil {
				return err
			}
			b, err := os.ReadFile(file)
			if err != nil {
				return err
			}
			if t.ITF, err = conformance.Canonical(b); err != nil {
				return err
			}
			mu.Lock()
			defer mu.Unlock()
			want.Tests[name] = t
			return nil
		})
	}
	if err := g.wait(); err != nil {
		return err
	}
	out, err := output(quint, "", slices.Concat([]string{"run", spec, "--backend=typescript"}, conformance.ToggleFlags)...)
	if err != nil {
		return err
	}
	want.Run = names(message, out)
	return write(filepath.Join(dir, "testdata", "traces.want.json"), want)
}
