package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
)

var (
	moduleHead = regexp.MustCompile(`(?m)^module (\w+) \{`)
	property   = regexp.MustCompile(`(?m)^  val (\w+)`)
	instanceOf = regexp.MustCompile(`^ import (\w+)\(`)
)

// models records what TLC finds in each module of models.qnt that ends in _model.
func models(quint, dir string) error {
	b, err := os.ReadFile(filepath.Join(dir, "models.qnt"))
	if err != nil {
		return err
	}
	spec := filepath.Join(work, "models.qnt")
	if err := os.WriteFile(spec, b, 0o600); err != nil {
		return err
	}

	bodies := map[string]string{}
	heads := moduleHead.FindAllSubmatchIndex(b, -1)
	for i, h := range heads {
		end := len(b)
		if i+1 < len(heads) {
			end = heads[i+1][0]
		}
		bodies[string(b[h[2]:h[3]])] = string(b[h[1]:end])
	}
	var (
		g  group
		mu sync.Mutex
	)
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	want := conformance.Models{Quint: strings.TrimSpace(version), Models: map[string]conformance.Model{}}
	for name, body := range bodies {
		isModel := strings.HasSuffix(name, "_model")
		if !isModel && !strings.HasSuffix(name, "_mistake") {
			continue
		}
		if m := instanceOf.FindStringSubmatch(body); m != nil {
			body = bodies[m[1]]
		}
		names := properties(body)
		g.start(func() error {
			return compile(quint, spec, name, names, filepath.Join(dir, "testdata", name+".ir.json"))
		})
		if !isModel {
			continue
		}
		g.start(func() error {
			log, err := verify(quint, spec, name)
			if err != nil {
				return err
			}
			n, err := states(name, log)
			mu.Lock()
			defer mu.Unlock()
			m := want.Models[name]
			m.States = n
			want.Models[name] = m
			return err
		})
		holds := map[string]bool{}
		mu.Lock()
		m := want.Models[name]
		m.Holds = holds
		want.Models[name] = m
		mu.Unlock()
		for _, p := range names {
			g.start(func() error {
				h, err := holdsInTLC(quint, spec, name, p)
				mu.Lock()
				defer mu.Unlock()
				holds[p] = h
				return err
			})
		}
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "models.want.json"), want)
}

func properties(body string) []string {
	var names []string
	for _, p := range property.FindAllStringSubmatch(body, -1) {
		names = append(names, p[1])
	}
	return names
}

// compile writes the IR of a module to the file to.
func compile(quint, spec, name string, properties []string, to string) error {
	args := []string{"compile", "--target=json", spec, "--main=" + name}
	if len(properties) > 0 {
		args = append(args, "--invariant="+strings.Join(properties, ","))
	}
	compiled, err := output(quint, "", args...)
	if err != nil {
		return err
	}
	ir, err := shrink([]byte(compiled))
	if err != nil {
		return err
	}
	return os.WriteFile(to, ir, 0o644)
}

func write(path string, v any) error {
	b, err := json.MarshalIndent(v, "", " ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}
