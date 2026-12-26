package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
)

// effectCases records the mistakes that Quint finds in the effects of the cases of effects.txt, and of calls of all built-in
// operators.
func effectCases(quint, dir string) error {
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	want := conformance.Effects{Quint: strings.TrimSpace(version), Specs: map[string][]conformance.Fault{}, Calls: map[string]string{}}
	specs, err := conformance.Specs(filepath.Join(dir, "effects.txt"))
	if err != nil {
		return err
	}
	calls, err := conformance.EffectCalls(filepath.Join(dir, "types.txt"), work)
	if err != nil {
		return err
	}
	var g group
	var mu sync.Mutex
	check := func(name, file, text string, add func([]conformance.Fault)) {
		g.start(func() error {
			path := filepath.Join(work, file+".qnt")
			if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
				return err
			}
			to := filepath.Join(work, file+".effects.json")
			_, runErr := output(quint, "", "typecheck", path, "--out", to)
			b, err := os.ReadFile(to)
			if err != nil {
				return fmt.Errorf("%s: %w: %w", name, err, runErr)
			}
			faults, err := conformance.FaultsOfQuint(b)
			if err != nil {
				return fmt.Errorf("%s: %w", name, err)
			}
			mu.Lock()
			defer mu.Unlock()
			add(faults)
			return nil
		})
	}
	for _, s := range specs {
		check(s.Name, s.Name, s.Text, func(f []conformance.Fault) { want.Specs[s.Name] = f })
	}
	i := 0
	for name, text := range calls {
		i++
		check(name, fmt.Sprintf("call%d", i), text, func(f []conformance.Fault) { want.Calls[name] = conformance.FaultText(text, f) })
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "effects.want.json"), want)
}
