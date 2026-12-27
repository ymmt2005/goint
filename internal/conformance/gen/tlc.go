package main

import (
	"errors"
	"fmt"
	"net"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/value"
)

// group runs functions at the same time, and collects their errors.
type group struct {
	wg   sync.WaitGroup
	mu   sync.Mutex
	errs []error
}

// slots limits how many functions of all groups run at the same time. Each run of TLC
// takes about 10 seconds, most of it on one core, and much memory.
var slots = make(chan struct{}, min(8, runtime.GOMAXPROCS(0)))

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

// freeEndpoint returns the flag for a server of its own. On WSL, only a port that was just in use refuses a connection, and Quint waits
// 5 seconds at others before it starts a server.
func freeEndpoint() (string, error) {
	l, err := net.Listen("tcp", "localhost:0")
	if err != nil {
		return "", err
	}
	defer l.Close()
	return fmt.Sprintf("--server-endpoint=localhost:%d", l.Addr().(*net.TCPAddr).Port), nil
}

// verify runs TLC on a module, with a server of its own.
func verify(quint, spec, name string, more ...string) (string, error) {
	run := func() (string, error) {
		endpoint, err := freeEndpoint()
		if err != nil {
			return "", err
		}
		args := []string{"verify", "--backend=tlc", "--verbosity=3", endpoint, spec, "--main=" + name}
		return output(quint, "", append(args, more...)...)
	}
	out, err := run()
	if err != nil && !strings.Contains(err.Error(), "SanyParser") {
		// On a busy machine, the server sometimes does not start. Otherwise, it says that it reads the program.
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

// tlcResults adds to each case what TLC gives for it. TLC does not print values as Quint does. So it says which of the known values is
// the right one: those of the evaluators, or that of goint.
func tlcResults(quint, spec, source string, cases map[string]map[string]conformance.Result) error {
	p, err := resolve.Load(spec)
	if err != nil {
		return err
	}
	main, err := p.Main("operators")
	if err != nil {
		return err
	}
	var g group
	var mu sync.Mutex
	for name, results := range cases {
		var values []string
		for _, r := range results {
			values = append(values, r.Value)
		}
		own, err := conformance.EvaluateIn(p, main, nil, []string{name}, exec.Options{})
		if err != nil {
			return err
		}
		if v, ok := own[name].(value.Value); ok {
			values = append(values, v.String())
		}
		slices.Sort(values)
		values = slices.DeleteFunc(slices.Compact(values), func(v string) bool { return v == "" })
		g.start(func() error {
			r, err := tlcResult(quint, source, name, values)
			mu.Lock()
			defer mu.Unlock()
			cases[name]["tlc"] = r
			return err
		})
	}
	return g.wait()
}

// oneCase is a line of operators.qnt with a case. No case has more lines.
var oneCase = regexp.MustCompile(`(?m)^  def (c_\w+) .*\n`)

// tlcResult returns the one of the values that TLC gives for a case, or conformance.Unknown for another one.
func tlcResult(quint, source, name string, values []string) (conformance.Result, error) {
	// Quint translates the whole module, and ends if it cannot translate one of the cases. So this leaves the others out.
	source = oneCase.ReplaceAllStringFunc(source, func(text string) string {
		if oneCase.FindStringSubmatch(text)[1] == name {
			return text
		}
		return ""
	})
	config := filepath.Join(work, name+".json")
	if err := os.WriteFile(config, []byte(`{"maxHeap": "-Xmx1G"}`), 0o600); err != nil {
		return conformance.Result{}, err
	}
	// verdict is the answer for whether the case equals a value.
	verdict := func(value string) (answer, error) {
		text := strings.Replace(source, "  // CASES\n", "  action init = n' = 0\n  val same = "+name+" == "+value+"\n", 1)
		file := filepath.Join(work, name+".qnt")
		if err := os.WriteFile(file, []byte(text), 0o600); err != nil {
			return "", err
		}
		_, err := verify(quint, file, "operators", "--invariant=same", "--tlc-config="+config)
		return answerOf(err)
	}
	for _, v := range values {
		if a, err := verdict(v); err != nil || a == holds {
			return conformance.Result{Value: v}, err
		}
	}
	// TLC cannot compare every pair of values, but each one with itself.
	switch a, err := verdict(name); {
	case err != nil:
		return conformance.Result{}, err
	case a == mistake:
		return conformance.Result{Error: "TLC"}, nil
	}
	return conformance.Result{Value: conformance.Unknown}, nil
}

// answer is what TLC says about an invariant.
type answer string

const (
	holds    answer = "holds"
	violated answer = "violated"
	mistake  answer = "mistake"
)

// isMistake finds what Quint prints if TLC stops with an error, or if there is no translation to TLA+.
var isMistake = regexp.MustCompile(`TLC encountered an error|internal error: while parsing in Apalache`)

// answerOf returns the answer in the error of verify. It returns the error if there is no answer in it, for instance since the server
// did not start. That must not look like a mistake that TLC found.
func answerOf(err error) (answer, error) {
	switch {
	case err == nil:
		return holds, nil
	case isViolated.MatchString(err.Error()):
		return violated, nil
	case isMistake.MatchString(err.Error()):
		return mistake, nil
	}
	return "", err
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
