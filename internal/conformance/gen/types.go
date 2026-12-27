package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
)

// typeCases records the types that Quint finds for the cases of types.txt and for the other
// specs of the suite, and which of the cases it refuses.
func typeCases(quint, dir, exampleDir string) error {
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	flags, err := flagsOf(quint, "typecheck")
	if err != nil {
		return err
	}
	want := conformance.Types{Quint: strings.TrimSpace(version), Flags: flags, Specs: map[string]conformance.Typed{}}
	specs, err := conformance.Specs(filepath.Join(dir, "types.txt"))
	if err != nil {
		return err
	}
	files, err := conformance.TypedFiles(dir, exampleDir)
	if err != nil {
		return err
	}
	for _, s := range specs {
		path := filepath.Join(work, s.Name+".qnt")
		if err := os.WriteFile(path, []byte(s.Text), 0o644); err != nil {
			return err
		}
		files[s.Name] = path
	}
	var g group
	var mu sync.Mutex
	for name, path := range files {
		g.start(func() error {
			to := filepath.Join(work, name+".typed.json")
			_, runErr := output(quint, "", "typecheck", path, "--out", to)
			b, err := os.ReadFile(to)
			if err != nil {
				return fmt.Errorf("%w: %w", err, runErr)
			}
			typed, ok := conformance.WrongNames(b)
			if !ok {
				if typed, err = conformance.TypesOfQuint(b); err != nil {
					return fmt.Errorf("%s: %w", name, err)
				}
			}
			mu.Lock()
			defer mu.Unlock()
			want.Specs[name] = typed
			return nil
		})
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "types.want.json"), want)
}
