package temporal_test

import (
	"errors"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// TestDecide has searches that say what is wrong. Decide must not give such an answer to anybody.
func TestDecide(t *testing.T) {
	// There is one state, and condition 1 is always true.
	g := (&judge.Steps{Initial: []uint32{0}, Kinds: [][]int{{1 << 1}}}).Graph()
	is, isNot := temporal.Infinitely(temporal.Cond(1)), temporal.Infinitely(temporal.Cond(2))
	stay := &temporal.Loop{States: []uint32{0}}
	paths := func(f *temporal.Formula) temporal.Step {
		return temporal.Step{Rule: temporal.Paths, Nodes: &temporal.Nodes{Often: []*temporal.Formula{f}}, Number: []uint32{1}}
	}
	broken := errors.New("broken")
	const bug = "This is a bug of goint: "
	for _, c := range []struct {
		name  string
		f     *temporal.Formula
		loop  *temporal.Loop
		proof []temporal.Step
		err   error
		// ignores says that the search does not look at the errors of the checker.
		ignores bool
		want    string
	}{
		{name: "a violation", f: isNot, loop: stay},
		{name: "a proof", f: is, proof: []temporal.Step{paths(is)}},
		{name: "a violation of what is true", f: is, loop: stay, want: bug + "the property is true for this behavior"},
		{name: "a violation without states", f: isNot, loop: &temporal.Loop{}, want: bug + "the loop goes back to no state"},
		{name: "no proof", f: is, want: bug + "the proof is not complete"},
		{name: "no proof of what is false", f: isNot, want: bug + "the proof is not complete"},
		{name: "a proof of what is false", f: isNot, proof: []temporal.Step{paths(isNot)}, want: bug + "the proof is not complete"},
		{name: "a wrong step", f: isNot, proof: []temporal.Step{{Rule: temporal.Never}}, want: bug + "the problem is not done"},
		{name: "a wrong step that the search ignores", f: isNot, proof: []temporal.Step{{Rule: temporal.Never}}, ignores: true, want: bug + "the proof is not complete"},
		{name: "a violation after a proof", f: is, loop: stay, proof: []temporal.Step{paths(is)}, want: bug + "the property is true for this behavior"},
		{name: "a step too many", f: is, proof: []temporal.Step{paths(is), {Rule: temporal.Never}}, want: bug + "there is nothing left to show"},
		{name: "an error of the search", f: is, proof: []temporal.Step{paths(is)}, err: broken, want: "broken"},
	} {
		loop, err := temporal.Decide(g, c.f, never, func(_ *temporal.Graph, _ *temporal.Formula, _ temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
			for _, s := range c.proof {
				if err := prove(s); err != nil && !c.ignores {
					return nil, err
				}
			}
			return c.loop, c.err
		})
		if c.want == "" {
			if loop != c.loop || err != nil {
				t.Errorf("%s: %v, %v", c.name, loop, err)
			}
		} else if loop != nil || err == nil || !strings.HasSuffix(err.Error(), c.want) {
			t.Errorf("%s: %v, %v, want: %s", c.name, loop, err, c.want)
		}
	}

	// An error of stop is not a bug, and it stays an error if stop changes its mind.
	first := true
	_, err := temporal.Decide(g, is, func(int) error {
		if first {
			first = false
			return broken
		}
		return nil
	}, func(_ *temporal.Graph, _ *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
		for range 2 {
			if stop(0) == nil {
				t.Error("the error is gone")
			}
		}
		return stay, nil
	})
	if err != broken {
		t.Errorf("%v, want: %v", err, broken)
	}
}

// TestDecideStops has a search that ignores that there is no room for what the checker must still show, and says that the property holds.
func TestDecideStops(t *testing.T) {
	// Each state is a component, and there is a goal for each of them.
	g := &temporal.Graph{Initial: []uint32{0}, True: judge.Kinds(judge.Conditions)}
	const states = 1 << 16
	step := temporal.Step{Rule: temporal.Paths, Nodes: &temporal.Nodes{Often: []*temporal.Formula{temporal.Infinitely(temporal.Cond(1))}}}
	for s := range uint32(states) {
		if s+1 < states {
			judge.Add(g, 0, s+1, 0)
		} else {
			judge.Add(g, 0)
		}
		step.Number = append(step.Number, states-s)
	}
	refused := errors.New("no room")
	for refuse := 1; ; refuse++ {
		asked := 0
		loop, err := temporal.Decide(g, temporal.Infinitely(temporal.Cond(1)), func(bytes int) error {
			if bytes > 0 {
				if asked++; asked == refuse {
					return refused
				}
			}
			return nil
		}, func(_ *temporal.Graph, _ *temporal.Formula, _ temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
			err := prove(step)
			if err != nil && asked < refuse {
				t.Error(err)
			}
			return nil, nil
		})
		if asked < refuse {
			if refuse < 3 {
				t.Errorf("there were only %d questions", asked)
			}
			break
		}
		if loop != nil || err != refused {
			t.Errorf("no room at question %d: %v, %v", refuse, loop, err)
		}
	}
}
