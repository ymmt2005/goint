package exec

import (
	"slices"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/value"
)

// checkWays compares the calls from a state with what random runs say of the same steps, and with the ways that a reader of the spec sees.
func checkWays(t *testing.T, text string, p *core.Program, from State, calls []Call) {
	t.Helper()
	ways, err := Ways(p.Conditions[1])
	if err != nil {
		t.Fatalf("%v\n%s", err, text)
	}
	listed := func(action string) bool {
		return slices.ContainsFunc(ways, func(w Way) bool { return w.Action == action })
	}
	for _, c := range calls {
		if !listed(c.Action) {
			t.Errorf("Ways lacks the action %q\n%s", c.Action, text)
		}
	}
	m, err := New(p, Options{Explain: true, Runs: true})
	if err != nil {
		t.Fatal(err)
	}
	r := m.Runner(new(atomic.Bool))
	for seed := range uint64(20) {
		r.Begin(seed)
		r.state = slices.Clone(from)
		ok, err := r.Do(1)
		if err != nil {
			t.Fatalf("%v\n%s", err, text)
		}
		if !ok {
			continue
		}
		name := ""
		var args []Arg
		for _, e := range r.Trace().Steps[0] {
			if e.Names {
				name, args = Declared(e.Name), e.Args
			}
		}
		if !slices.ContainsFunc(calls, func(c Call) bool {
			return c.Action == name && !slices.ContainsFunc(args, func(a Arg) bool {
				return a.Name != "_" && !slices.ContainsFunc(c.Data, func(d Arg) bool { return d.Name == a.Name && value.Equal(d.Value, a.Value) })
			})
		}) {
			t.Errorf("a run takes the action %q with %v, which is no call of the step\n%s", name, args, text)
		}
	}
}

// TestWays checks what a reader of the spec can know of each way.
func TestWays(t *testing.T) {
	const actions = `
  var n: int
  action init = n' = 0
  action up = n' = n + 1
  action move(k) = all { k > 0, n' = k }
  action same = if (n > 1) n' = 1 else n' = 2
  action either = if (n > 1) up else same
  action picks = { nondet a = 1.to(3).oneOf() nondet b = Bool.oneOf() if (b) n' = a else move(a) }
`
	for _, c := range []struct {
		step string
		want []string
	}{
		{"up", []string{"up"}},
		{"n' = 1", []string{""}},
		{"any { up, n' = 3, all { true, same } }", []string{"up", "", "same"}},
		{"any { either, all { n > 5, up } }", []string{"either", "up if"}},
		{"any { all { n > 5, up }, up }", []string{"up"}},
		{"{ nondet k = 1.to(9).oneOf() any { move(k), picks } }", []string{"move k if", "picks k a b if"}},
		{"if (n > 2) { if (n > 3) up else same } else same", []string{"up if", "same if"}},
		{"if (n > 2) move(1) else move(2)", []string{"move if"}},
		{"if (n > 2) any { up, same } else up", []string{"up", "same if"}},
		{"if (n > 2) up else same", []string{"up if", "same if"}},
		{"all { 1 > 0, any { up, same } }", []string{"up if", "same if"}},
	} {
		p := programOf(t, "module main {"+actions+"  action step = "+c.step+"\n}")
		ways, err := Ways(p.Conditions[1])
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for _, w := range ways {
			s := w.Action
			for _, p := range w.Picks {
				s += " " + p.Local.Name
				if p.Type == nil {
					t.Errorf("%s: the choice %s has no type", c.step, p.Local.Name)
				}
			}
			if w.Guarded {
				s += " if"
			}
			got = append(got, s)
		}
		if !slices.Equal(got, c.want) {
			t.Errorf("%s: got %q, want %q", c.step, got, c.want)
		}
	}
}

// TestManyWays checks that conditions that make no difference do not multiply the ways, and that there is an end if others do.
func TestManyWays(t *testing.T) {
	same, other := "module main { var n: int action init = n' = 0 action a = true action b = true action step = all { ", ""
	other = same
	for range 30 {
		same += "if (n > 1) n > 2 else n > 3, "
		other += "any { a, b, n > 2 }, if (n > 1) a else b, "
	}
	if ways, err := Ways(programOf(t, same+"n' = 1 } }").Conditions[1]); err != nil || len(ways) != 1 {
		t.Errorf("got %v, %v", ways, err)
	}
	if _, err := Ways(programOf(t, other+"n' = 1 } }").Conditions[1]); err != ErrWays {
		t.Errorf("got the error %v", err)
	}
}
