package conformance

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/reference"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/types"
	"github.com/ymmt2005/goint/internal/value"
)

// meaning returns the reference for some conditions of a module.
func meaning(p *resolve.Program, main *resolve.Module, conditions ...string) (*reference.Spec, error) {
	p, err := p.WithTests(main, conditions)
	if err != nil {
		return nil, err
	}
	info, err := types.Check(p)
	if err != nil {
		return nil, err
	}
	return reference.New(p, info), nil
}

// behaviors has the states of a model by the reference, and which of them follow each other.
type behaviors struct {
	spec   *reference.Spec
	states []reference.State
	// The first states are the initial ones.
	initial int
	// next has the states after each state. The first of them is the state itself, since a behavior can stay there.
	next [][]int
}

// behaviorsOf looks at all states of a model, with the initial action as condition 0 and the step as condition 1.
func behaviorsOf(s *reference.Spec) (*behaviors, error) {
	const limit = 10000
	b := &behaviors{spec: s}
	at := map[string]int{}
	find := func(state reference.State) int {
		key := state.String()
		i, ok := at[key]
		if !ok {
			i = len(b.states)
			at[key], b.states = i, append(b.states, state)
		}
		return i
	}
	first, err := s.Next(0, nil)
	if err != nil {
		return nil, err
	}
	for _, state := range first {
		find(state)
	}
	b.initial = len(b.states)
	for i := 0; i < len(b.states); i++ {
		if len(b.states) > limit {
			return nil, fmt.Errorf("more than %d states", limit)
		}
		states, err := s.Next(1, b.states[i])
		if err != nil {
			return nil, err
		}
		next := []int{i}
		for _, state := range states {
			if n := find(state); !slices.Contains(next, n) {
				next = append(next, n)
			}
		}
		b.next = append(b.next, next)
	}
	return b, nil
}

// TestReference compares the reference with the answers of Quint and TLC about random specs.
func TestReference(t *testing.T) {
	b, err := os.ReadFile("testdata/random.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var want Random
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	temporal := 0
	for kind, batches := range want.Batches {
		for _, number := range slices.Sorted(maps.Keys(batches)) {
			b := NewRandomBatch(kind, number)
			for _, answer := range batches[number].Answers {
				if kind == RandomTemporal && answer != Refused {
					temporal++
				}
			}
			if b.Texts != nil || len(batches[number].Answers) == 0 {
				continue
			}
			t.Run(fmt.Sprintf("%s/%d", kind, number), func(t *testing.T) {
				t.Parallel()
				if err := referenceAnswers(kind, b, batches[number].Answers); err != nil {
					t.Error(err)
				}
			})
		}
	}
	if temporal < 350 {
		t.Errorf("TLC has only %d answers about random temporal properties", temporal)
	}
}

func referenceAnswers(kind RandomKind, b *RandomBatch, want []string) error {
	if b.Values != nil {
		p, main, err := specgen.Load(map[string]string{"main.qnt": b.Values.Text})
		if err != nil {
			return err
		}
		conditions := []string{"init"}
		for _, n := range b.Values.Names {
			conditions = append(conditions, n+" == "+n)
		}
		s, err := meaning(p, main, conditions...)
		if err != nil {
			return err
		}
		states, err := s.Next(0, nil)
		if err != nil {
			return err
		}
		var state reference.State
		if len(states) > 0 {
			state = states[0]
		}
		for i, name := range b.Values.Names {
			v, err := s.Side(i+1, state)
			var answer string
			if e := (*value.Error)(nil); errors.As(err, &e) {
				if answer = e.Code; strings.Contains(e.Message, "several values") || e.Message == "Division by zero" && want[i] == "QNT501" {
					// As in TestRandom.
					continue
				}
			} else {
				answer = Hash(v.String())
			}
			if answer != want[i] {
				return fmt.Errorf("%s: the reference gives %v %v, and Quint does not:\n%s", name, v, err, definitionOf(b.Values.Text, name))
			}
		}
		return nil
	}
	if b.Temporal != nil {
		return referenceTemporal(b.Temporal, want)
	}
	p, main, err := specgen.Load(b.Model.Files)
	if err != nil {
		return err
	}
	if kind == RandomTests {
		s, err := meaning(p, main, b.Model.Tests...)
		if err != nil {
			return err
		}
		for i, name := range b.Model.Tests {
			answer := map[string]string{Passed: "true", "QNT511": "false"}[want[i]]
			if answer == "" {
				answer = want[i]
			}
			if got := s.Results(i); !got[answer] {
				return fmt.Errorf("%s: the reference gives %v, and Quint %s\n%s", name, got, want[i], allFiles(b.Model))
			}
		}
		return nil
	}
	s, err := meaning(p, main, slices.Concat([]string{"init", "step"}, b.Model.Invariants)...)
	if err != nil {
		return err
	}
	all, err := behaviorsOf(s)
	if err != nil {
		return err
	}
	got := []string{strconv.Itoa(len(all.states))}
	for i := range b.Model.Invariants {
		answer := Holds
		for _, state := range all.states {
			v, err := s.Value(i+2, state)
			if err != nil {
				return err
			}
			if v == value.Bool(false) {
				answer = Violated
				break
			}
		}
		got = append(got, answer)
	}
	if !slices.Equal(got, want) {
		return fmt.Errorf("the reference gives %v, and TLC %v\n%s", got, want, allFiles(b.Model))
	}
	return nil
}

// TestReferenceOfOperators compares the reference with Quint for every expression of operators.qnt.
func TestReferenceOfOperators(t *testing.T) {
	b, err := os.ReadFile("testdata/operators.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var suite Suite
	if err := json.Unmarshal(b, &suite); err != nil {
		t.Fatal(err)
	}
	p := load(t, "operators.qnt")
	names := slices.Sorted(maps.Keys(suite.Cases))
	var conditions []string
	for _, n := range names {
		conditions = append(conditions, n+" == "+n)
	}
	s, err := meaning(p, p.Modules[len(p.Modules)-1], conditions...)
	if err != nil {
		t.Fatal(err)
	}
	for i, name := range names {
		v, err := s.Side(i, nil)
		var got Result
		if e := (*value.Error)(nil); errors.As(err, &e) {
			got.Error = e.Code
		} else {
			got.Value = v.String()
		}
		want := suite.Cases[name]
		if d, ok := deviations[name]; ok {
			if got.Value+got.Error != d.result {
				t.Errorf("%s: got %+v (%v), want %s, because %s", name, got, err, d.result, d.reason)
			}
		} else if got != want["typescript"] && got != want["rust"] {
			t.Errorf("%s: got %+v (%v), but Quint gives %+v", name, got, err, want)
		}
	}
}

// TestReferenceOfModels compares the reference with TLC for the smaller models of models.qnt.
func TestReferenceOfModels(t *testing.T) {
	b, err := os.ReadFile("testdata/models.want.json")
	if err != nil {
		t.Fatal(err)
	}
	var models Models
	if err := json.Unmarshal(b, &models); err != nil {
		t.Fatal(err)
	}
	for name, want := range models.Models {
		if want.States > 10000 {
			continue
		}
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			p := load(t, "models.qnt")
			main, err := p.Main(name)
			if err != nil {
				t.Fatal(err)
			}
			properties := slices.Sorted(maps.Keys(want.Holds))
			s, err := meaning(p, main, slices.Concat([]string{"init", "step"}, properties)...)
			if err != nil {
				t.Fatal(err)
			}
			all, err := behaviorsOf(s)
			if err != nil {
				t.Fatal(err)
			}
			if len(all.states) != want.States {
				t.Errorf("%d states. TLC finds %d", len(all.states), want.States)
			}
			for i, property := range properties {
				holds := !slices.ContainsFunc(all.states, func(state reference.State) bool {
					v, err := s.Value(i+2, state)
					if err != nil {
						t.Fatal(err)
					}
					return v == value.Bool(false)
				})
				if holds != want.Holds[property] {
					t.Errorf("%s holds: %v. TLC says %v", property, holds, want.Holds[property])
				}
			}
		})
	}
}

// TestReferenceOfEarlyReads checks that something from before the first state does not get the value of a later one.
func TestReferenceOfEarlyReads(t *testing.T) {
	p := load(t, "tests.qnt")
	main, err := p.Main("lacking")
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"earlyValueTest", "earlyArgumentTest"} {
		s, err := meaning(p, main, name)
		if err != nil {
			t.Fatal(err)
		}
		if got := s.Results(0); len(got) != 1 || !got["QNT502"] {
			t.Errorf("%s: got %v, want only QNT502", name, got)
		}
	}
}
