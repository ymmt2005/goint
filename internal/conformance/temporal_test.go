package conformance

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/reference"
	"github.com/ymmt2005/goint/internal/specgen"
)

// mistake returns a mistake that a condition of a property has in some state.
func (b *behaviors) mistake(property int) error {
	for i, next := range b.next {
		for _, n := range next {
			if err := b.spec.Mistake(property, b.states[i], b.states[n]); err != nil {
				return err
			}
		}
	}
	return nil
}

// bad returns the shortest behavior for which a property is false, or nil. It looks at some of them, and tried is the number of states up to which these are all.
func (b *behaviors) bad(property, most, tries int) (path *reference.Path, tried int, err error) {
	var paths [][]int
	for i := range b.initial {
		paths = append(paths, []int{i})
	}
	for tried < most {
		var longer [][]int
		for _, p := range paths {
			var states []reference.State
			for _, i := range p {
				states = append(states, b.states[i])
			}
			next := b.next[p[len(p)-1]]
			for back, i := range p {
				if !slices.Contains(next, i) {
					continue
				}
				if tries--; tries < 0 {
					return nil, tried, nil
				}
				path := reference.Path{States: states, Back: back}
				if holds, err := b.spec.Holds(property, path); err != nil || !holds {
					return &path, tried, err
				}
			}
			for _, i := range next {
				longer = append(longer, append(slices.Clip(p), i))
			}
		}
		paths = longer
		tried++
	}
	return nil, tried, nil
}

// answer returns what the reference says about a property. That it holds means that it is true for all behaviors with up to five states, and for some that are longer.
func (b *behaviors) answer(property int) (string, error) {
	const enough = 5
	if b.mistake(property) != nil {
		return Fails, nil
	}
	path, tried, err := b.bad(property, 9, 2000)
	switch {
	case err != nil:
		return "", err
	case path != nil:
		return Violated, nil
	case tried < enough:
		return "", fmt.Errorf("there are too many behaviors with %d states", tried+1)
	}
	return Holds, nil
}

// TestTemporalMeaning compares the reference with TLC on the questions about temporal properties. Some specs have too many states for it.
func TestTemporalMeaning(t *testing.T) {
	var want Temporal
	readJSON(t, "testdata/temporal.want.json", &want)
	calls, err := TemporalCalls(".")
	if err != nil {
		t.Fatal(err)
	}
	if len(calls) != len(want.Answers) {
		t.Errorf("%d questions, and %d answers of TLC", len(calls), len(want.Answers))
	}
	small := map[string]bool{"temporal.qnt": true, "tlcLeadsTo.qnt": true, "temporalTest.qnt": true, "weakFairness.qnt": true, "strongFairness.qnt": true, "actionProperties.qnt": true}
	large := map[string]bool{"credits": true, "creditsUnguarded": true, "concurrentTransitions": true}
	compared := 0
	for _, c := range calls {
		tlc := want.Answers[c.String()]
		if tlc == "" {
			t.Errorf("there is no answer for %v", c)
		}
		if !small[filepath.Base(c.File)] || large[c.Main] {
			continue
		}
		refused := strings.HasPrefix(tlc, Refused)
		if !refused {
			compared++
		}
		t.Run(c.String(), func(t *testing.T) {
			t.Parallel()
			p := load(t, c.File)
			main, err := p.Main(c.Main)
			if err != nil {
				t.Fatal(err)
			}
			step := c.Step
			if step == "" {
				step = "step"
			}
			s, err := meaning(p, main, "init", step, c.Property)
			if err != nil {
				t.Fatal(err)
			}
			b, err := behaviorsOf(s)
			if err != nil {
				t.Fatal(err)
			}
			if got, err := b.answer(2); err != nil || got != tlc && !refused {
				t.Errorf("the reference gives %s: %v, and TLC %s", got, err, tlc)
			}
		})
	}
	if compared < 95 {
		t.Errorf("only %d answers to compare", compared)
	}
}

// referenceTemporal compares the reference with TLC on random temporal properties.
func referenceTemporal(spec *specgen.Temporal, want []string) error {
	p, main, err := specgen.Load(map[string]string{"main.qnt": spec.Text(spec.Names...)})
	if err != nil {
		return err
	}
	s, err := meaning(p, main, slices.Concat([]string{"init", "step"}, spec.Names)...)
	if err != nil {
		return err
	}
	b, err := behaviorsOf(s)
	if err != nil {
		return err
	}
	// A formula takes an action for a relation between two states. That must be true for the same steps that the action makes.
	for _, from := range b.states {
		made, err := s.Next(1, from)
		if err != nil {
			return err
		}
		for _, to := range b.states {
			related, err := s.Holds(1, reference.Path{States: []reference.State{from, to}, Back: 1})
			if err != nil {
				return err
			}
			if makes := slices.ContainsFunc(made, func(n reference.State) bool { return n.String() == to.String() }); related != makes {
				return fmt.Errorf("%v to %v: the relation is %t, and the action makes the step: %t\n%s", from, to, related, makes, spec.Text())
			}
		}
	}
	for i, name := range spec.Names {
		if want[i] == Refused {
			continue
		}
		if got, err := b.answer(2 + i); err != nil || got != want[i] {
			return fmt.Errorf("%s: the reference gives %s: %v, and TLC %s\n%s", name, got, err, want[i], spec.Text(name))
		}
	}
	return nil
}

func readJSON(t *testing.T, path string, to any) {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, to); err != nil {
		t.Fatal(err)
	}
}
