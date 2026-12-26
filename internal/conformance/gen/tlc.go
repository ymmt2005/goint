package main

import (
	"errors"
	"fmt"
	"regexp"
	"strconv"
	"sync"
	"sync/atomic"
)

// group runs functions at the same time, and collects their errors.
type group struct {
	wg   sync.WaitGroup
	mu   sync.Mutex
	errs []error
}

// slots limits how many functions of all groups run at the same time. Each run of TLC
// takes about 10 seconds, most of it on one core.
var slots = make(chan struct{}, 6)

func (g *group) start(f func() error) {
	g.wg.Go(func() {
		slots <- struct{}{}
		defer func() { <-slots }()
		if err := f(); err != nil {
			g.mu.Lock()
			defer g.mu.Unlock()
			g.errs = append(g.errs, err)
		}
	})
}

func (g *group) wait() error {
	g.wg.Wait()
	return errors.Join(g.errs...)
}

const firstPort = 18950

var ports atomic.Int32

// verify runs TLC on a module, with a server of its own.
func verify(quint, spec, name string, more ...string) (string, error) {
	run := func() (string, error) {
		args := []string{
			"verify", "--backend=tlc", "--verbosity=3", fmt.Sprintf("--server-endpoint=localhost:%d", firstPort+ports.Add(1)), spec, "--main=" + name,
		}
		return output(quint, "", append(args, more...)...)
	}
	out, err := run()
	if err != nil && !isViolated.MatchString(err.Error()) {
		// On a busy machine, the server sometimes does not start.
		out, err = run()
	}
	if err != nil {
		err = fmt.Errorf("%s %v: %w", name, more, err)
	}
	return out, err
}

// isViolated finds what TLC prints for a property that is false in a state.
var isViolated = regexp.MustCompile(`is violated|is equal to FALSE`)

// holdsInTLC reports whether a property is true in every state of a module.
func holdsInTLC(quint, spec, name, property string) (bool, error) {
	_, err := verify(quint, spec, name, "--invariant="+property)
	if err != nil && isViolated.MatchString(err.Error()) {
		return false, nil
	}
	return err == nil, err
}

var distinctStates = regexp.MustCompile(`(\d+) distinct states found, 0 states left`)

// states returns the number of different states from the output of TLC.
func states(name, log string) (int, error) {
	found := distinctStates.FindStringSubmatch(log)
	if found == nil {
		return 0, fmt.Errorf("%s: TLC does not say how many states there are:\n%s", name, log)
	}
	return strconv.Atoi(found[1])
}
