package main

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/conformance"
	"github.com/ymmt2005/goint/internal/specgen"
)

// temporalCalls records what TLC says about the temporal properties of the suite.
func temporalCalls(quint, dir string) error {
	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	calls, err := conformance.TemporalCalls(dir)
	if err != nil {
		return err
	}
	want := conformance.Temporal{Quint: strings.TrimSpace(version), Answers: map[string]string{}}
	var g group
	var mu sync.Mutex
	for i, c := range calls {
		g.start(func() error {
			spec := filepath.Join(dir, c.File)
			if c.Alone {
				b, err := os.ReadFile(spec)
				if err != nil {
					return err
				}
				spec = filepath.Join(work, fmt.Sprintf("temporal%d.qnt", i))
				if err := os.WriteFile(spec, []byte(c.Text(string(b))), 0o600); err != nil {
					return err
				}
			}
			var more []string
			if c.Step != "" {
				more = append(more, "--step="+c.Step)
			}
			answer, err := temporalInTLC(quint, spec, c.Main, c.Property, more...)
			if m := (*stop)(nil); c.IsMistake() && errors.As(err, &m) {
				answer, err = conformance.Fails, nil
			}
			mu.Lock()
			defer mu.Unlock()
			want.Answers[c.String()] = answer
			return err
		})
	}
	if err := g.wait(); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "temporal.want.json"), want)
}

// refusals are the messages with which TLC refuses a property. It gives no answer about one that is true for every behavior, whatever the spec is.
var refusals = regexp.MustCompile(`(?:\[\]|<>) followed by action not of form .*|TLC cannot handle the temporal formula|Action used where only temporal formula or state predicate allowed|` +
	`is an action-level formula|is a tautology|Temporal formulas containing actions must be of forms .*`)

// violations are the messages about a property that is false.
var violations = regexp.MustCompile(`(?:Property|Invariant|Action property) .+ is violated|Temporal propert(?:y .+ was|ies were) violated`)

// stopped are the messages with which TLC stops at a mistake in a condition. The last one is also a part of other answers.
var stopped = regexp.MustCompile(`TLC was unable to fingerprint|The error occurred when TLC was evaluating the nested|The behavior up to this point is`)

// stop is a run in which TLC stops at a mistake.
type stop struct{ error }

// temporalInTLC returns the answer about a property.
func temporalInTLC(quint, spec, main, property string, more ...string) (string, error) {
	_, err := verify(quint, spec, main, append(more, "--temporal="+property)...)
	if err == nil {
		return conformance.Holds, nil
	}
	out := err.Error()
	switch reason := refusals.FindString(out); {
	case conformance.StatusOf(out) == "violation" && violations.MatchString(out):
		return conformance.Violated, nil
	case reason != "":
		return conformance.Refused + " " + strings.TrimSpace(reason), nil
	case stopped.MatchString(out):
		return "", &stop{err}
	}
	return "", err
}

func askTemporal(quint, dir string, t *specgen.Temporal) ([]string, error) {
	if err := os.Mkdir(dir, 0o700); err != nil {
		return nil, err
	}
	var out []string
	for _, name := range t.Names {
		spec := filepath.Join(dir, name+".qnt")
		if err := os.WriteFile(spec, []byte(t.Text(name)), 0o600); err != nil {
			return nil, err
		}
		answer, err := temporalInTLC(quint, spec, "main", name)
		if err != nil {
			return nil, err
		}
		answer, _, _ = strings.Cut(answer, " ")
		out = append(out, answer)
	}
	return out, nil
}
