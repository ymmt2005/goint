package modeltest

import (
	"reflect"
	"testing"

	"github.com/ymmt2005/goint/spec"
)

// A door opens and closes. Ann can pay only while it is open, and then it stays open.
type door struct{ Open, Paid bool }

func (d *door) Step() {}

func (d *door) PaysInTheEnd() spec.Temporal {
	return spec.EventuallyAlways(func() bool { return d.Paid })
}

func (d *door) PaysIfOpen() spec.Temporal {
	return spec.ForEach(spec.SetOf(true), func(open bool) spec.Temporal {
		return spec.LeadsTo(func() bool { return d.Open == open }, func() bool { return d.Paid })
	})
}

func (d *door) PaidIsForever(next *door) bool { return !d.Paid || next.Paid }
func (d *door) NeverCloses(next *door) bool   { return !d.Open || next.Open }

func (d *door) HasMistakeWhenPaid() spec.Temporal {
	return spec.LeadsTo(func() bool {
		if d.Paid {
			panic("a mistake")
		}
		return true
	}, func() bool { return d.Paid })
}

// doors has the states and steps of the door, with the marks for paying.
func doors(pay ...spec.Mark) *explorer[*door] {
	turn := []spec.Mark{{Of: spec.ListOf[any]("turn")}}
	return &explorer[*door]{
		states:  []*door{{}, {Open: true}, {Open: true, Paid: true}},
		first:   []step{{}, {call: &spec.Call{}}, {call: &spec.Call{}}},
		changes: map[int][]change{0: {{1, turn}}, 1: {{0, turn}, {2, pay}}},
	}
}

func method(t *testing.T, name string) reflect.Method {
	m, ok := reflect.TypeFor[*door]().MethodByName(name)
	if !ok {
		t.Fatalf("no method %s", name)
	}
	return m
}

// This is the door of proofs/Goint/Model/Examples.lean.
func TestOnlyStrongFairnessIsEnough(t *testing.T) {
	for name, c := range map[string]struct {
		pay  []spec.Mark
		want bool
	}{
		"none":   {nil, false},
		"weak":   {[]spec.Mark{{}}, false},
		"strong": {[]spec.Mark{{Strong: true}}, true},
	} {
		for _, property := range []string{"PaysInTheEnd", "PaysIfOpen"} {
			if wrong := doors(c.pay...).checkTemporal(method(t, property)); (wrong == "") != c.want {
				t.Errorf("%s with fairness %s: %q", property, name, wrong)
			}
		}
	}
}

func TestPropertiesOfSteps(t *testing.T) {
	if wrong := doors().checkSteps(method(t, "PaidIsForever")); wrong != "" {
		t.Error(wrong)
	}
	if doors().checkSteps(method(t, "NeverCloses")) == "" {
		t.Error("nobody notices that the door closes")
	}
}

// The mistake is only in a state in which the second function of LeadsTo is true.
func TestMistakeInLeadsTo(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Error("nobody notices the mistake")
		}
	}()
	doors(spec.Mark{Strong: true}).checkTemporal(method(t, "HasMistakeWhenPaid"))
}
