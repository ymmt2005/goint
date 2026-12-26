package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/conformance"
)

var (
	moduleHead     = regexp.MustCompile(`(?m)^module (\w+) \{`)
	property       = regexp.MustCompile(`(?m)^  val (\w+)`)
	instanceOf     = regexp.MustCompile(`^ import (\w+)\(`)
	distinctStates = regexp.MustCompile(`(\d+) distinct states found, 0 states left`)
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
	// Several checks run at the same time, since each takes about 10 seconds.
	var (
		wg    sync.WaitGroup
		mu    sync.Mutex
		errs  []error
		ports atomic.Int32
		limit = make(chan struct{}, 6)
	)
	ports.Store(firstPort)
	start := func(f func() error) {
		wg.Go(func() {
			limit <- struct{}{}
			defer func() { <-limit }()
			if err := f(); err != nil {
				mu.Lock()
				defer mu.Unlock()
				errs = append(errs, err)
			}
		})
	}
	// verify runs TLC with a server of its own.
	verify := func(name string, more ...string) (string, error) {
		args := []string{
			"verify", "--backend=tlc", "--verbosity=3", fmt.Sprintf("--server-endpoint=localhost:%d", ports.Add(1)), spec, "--main=" + name,
		}
		out, err := output(quint, "", append(args, more...)...)
		if err != nil {
			err = fmt.Errorf("%s %v: %w", name, more, err)
		}
		return out, err
	}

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
		start(func() error { return compile(quint, dir, spec, name, names) })
		if !isModel {
			continue
		}
		start(func() error {
			log, err := verify(name)
			if err != nil {
				return err
			}
			found := distinctStates.FindStringSubmatch(log)
			if found == nil {
				return fmt.Errorf("%s: TLC does not say how many states there are:\n%s", name, log)
			}
			n, err := strconv.Atoi(found[1])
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
			start(func() error {
				_, err := verify(name, "--invariant="+p)
				if err != nil && !isViolated.MatchString(err.Error()) {
					return err
				}
				mu.Lock()
				defer mu.Unlock()
				holds[p] = err == nil
				return nil
			})
		}
	}
	wg.Wait()
	if err := errors.Join(errs...); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "models.want.json"), want)
}

const firstPort = 18950

// isViolated finds what TLC prints for a property that is false in a state.
var isViolated = regexp.MustCompile(`is violated|is equal to FALSE`)

func properties(body string) []string {
	var names []string
	for _, p := range property.FindAllStringSubmatch(body, -1) {
		names = append(names, p[1])
	}
	return names
}

// compile writes the IR of a module.
func compile(quint, dir, spec, name string, properties []string) error {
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
	return os.WriteFile(filepath.Join(dir, "testdata", name+".ir.json"), ir, 0o644)
}

func write(path string, v any) error {
	b, err := json.MarshalIndent(v, "", " ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}
