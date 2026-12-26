package check

import (
	"context"
	"errors"
	"fmt"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/value"
)

// outcome returns everything that Run returned as text.
func outcome(r *Result, err error) string {
	var e *SpecError
	if errors.As(err, &e) {
		return fmt.Sprintf("%v at %v", err, e.Trace.States)
	}
	if err != nil {
		return err.Error()
	}
	return describe(r)
}

// TestMistakes checks what Run makes of a mistake that shows only in some states, and that
// it is the same however the search goes.
func TestMistakes(t *testing.T) {
	for _, c := range []struct {
		model, step string
		invariants  []string
		want        string
	}{
		// Of the 5 states with this mistake, the first one counts.
		{"step_mistake", "q::step", nil, "after 0 steps: [QNT503] Division by zero at [[21 0]]"},
		// The invariant is false for 30, before the mistake at 50.
		{"step_mistake", "q::step", []string{"early"}, "200 states, depth 0, complete false\nearly:\n  0: a = 30 b = 0\n    init 0\n    i = 30 1\nafter 0 steps: early: [QNT503] Division by zero at [[50 0]]\n"},
		// The invariant is false for 70, after the mistake at 50.
		{"step_mistake", "q::step", []string{"late"}, "after 0 steps: late: [QNT503] Division by zero at [[50 0]]"},
		{"step_mistake", "q::step", []string{"late", "early"}, "200 states, depth 0, complete false\nearly:\n  0: a = 30 b = 0\n    init 0\n    i = 30 1\nafter 0 steps: late: [QNT503] Division by zero at [[50 0]]\n"},
		// One invariant is false in the state in which the other one has the mistake.
		{"step_mistake", "q::step", []string{"late", "same"}, "200 states, depth 0, complete false\nsame:\n  0: a = 50 b = 0\n    init 0\n    i = 50 1\nafter 0 steps: late: [QNT503] Division by zero at [[50 0]]\n"},
		// Nothing uses the argument with the mistake.
		{"argument_mistake", "q::step", nil, "after 2 steps: [QNT503] Division by zero at [[0 0] [0 1] [0 2]]"},
		{"name_mistake", "q::step", nil, "after 0 steps: [QNT503] Division by zero at [[0]]"},
		{"init_mistake", "q::step", nil, "after 0 steps: [QNT503] Division by zero at []"},
		{"choice_mistake", "q::step", nil, "after 0 steps: [QNT503] Division by zero at [[0]]"},
		{"huge_mistake", "q::step", []string{"holds"}, "20000 states, depth 0, complete true\n"},
		{"nothing_mistake", "q::step", nil, "the initial action allows no state"},
	} {
		t.Run(fmt.Sprint(c.model, c.invariants), func(t *testing.T) {
			spec := load(t, c.model)
			for i := range 16 {
				o := Options{Init: "q::init", Step: c.step, Invariants: c.invariants, Workers: 1 + i%8, noSkip: i%3 == 0}
				if got := outcome(Run(t.Context(), spec, o)); got != c.want {
					t.Fatalf("with %+v:\n%s\nwant:\n%s", o, got, c.want)
				}
			}
		})
	}
}

// TestCancel checks that Run ends soon although a single step or property takes forever.
func TestCancel(t *testing.T) {
	for _, name := range []string{"endless_mistake", "endless2_mistake", "endless3_mistake"} {
		t.Run(name, func(t *testing.T) { testCancel(t, load(t, name)) })
	}
}

func testCancel(t *testing.T, spec *ir.Spec) {
	for _, o := range []Options{
		{Init: "q::init", Step: "q::step"},
		{Init: "q::init", Step: "q::init", Invariants: []string{"slow"}},
		{Init: "q::step", Step: "q::step"},
	} {
		if o.Init == "q::step" {
			// As an initial action, it must not read a variable, which this one does not.
			o.Step = "q::init"
		}
		ctx, cancel := context.WithTimeout(t.Context(), 50*time.Millisecond)
		start := time.Now()
		_, err := Run(ctx, spec, o)
		cancel()
		if !errors.Is(err, context.DeadlineExceeded) {
			t.Errorf("%+v: got %v", o, err)
		}
		if d := time.Since(start); d > 5*time.Second {
			t.Errorf("%+v: it took %v to stop", o, d)
		}
	}
}

// TestLimitInsideLevel checks that a single step that leads to too many states ends soon after MaxStates.
func TestLimitInsideLevel(t *testing.T) {
	r, err := Run(t.Context(), load(t, "many_mistake"), Options{Init: "q::init", Step: "q::step", MaxStates: 1000})
	if err != nil {
		t.Fatal(err)
	}
	if r.States <= 1000 || r.States > 1000+runtime.GOMAXPROCS(0) || r.Complete {
		t.Errorf("%d states, complete %v", r.States, r.Complete)
	}
}

// TestCollisions checks that states with the same hash stay different.
func TestCollisions(t *testing.T) {
	defer func(m uint64) { hashMask = m }(hashMask)
	for _, name := range []string{"choices_model", "arguments_model", "ghosts_model", "leases_unchecked_model", "sets_model"} {
		o := Options{Init: "q::init", Step: "q::step"}
		spec := load(t, name)
		o.Observations = given(t, spec, models(t)[name])
		hashMask = ^uint64(0)
		want := outcome(Run(t.Context(), spec, o))
		for _, mask := range []uint64{0, 1, 0x700} {
			hashMask = mask
			if got := outcome(Run(t.Context(), spec, o)); got != want {
				t.Errorf("%s with the hash mask %x:\n%s\nwant:\n%s", name, mask, got, want)
			}
		}
	}
}

// TestRows reads old rows while others are added.
func TestRows(t *testing.T) {
	r := rows[value.Value]{columns: 2}
	const n = 5 * pageSize
	seen := make(chan uint32, n)
	go func() {
		defer close(seen)
		for i := range n {
			seen <- r.add([]value.Value{value.Int(i), value.Int(-i)})
		}
	}()
	for i := range seen {
		if got := r.at(i); got[0] != value.Value(value.Int(i)) || got[1] != value.Value(-value.Int(i)) {
			t.Fatalf("row %d is %v", i, got)
		}
	}
}

func TestUnknownNameHelps(t *testing.T) {
	_, err := Run(t.Context(), load(t, "leases_checked_model"), Options{Init: "q::init", Step: "q::step", Invariants: []string{"holds"}})
	if err == nil || !strings.Contains(err.Error(), "::holds") {
		t.Errorf("got %v", err)
	}
}

// TestOrder checks that the first step to a state counts, and the first run of a branch,
// although another worker comes earlier with a later one.
func TestOrder(t *testing.T) {
	at := func(from, branch, nth uint32) step { return step{from, branch, nth} }
	s := newStore(1)
	add := func(parent ref, depth uint32, st step) { s.add([]uint32{7}, origin{parent, depth, st}) }
	add(5, 1, at(5, 0, 0))
	for _, c := range []struct {
		depth uint32
		at    step
		want  step
	}{
		{1, at(5, 0, 1), at(5, 0, 0)},
		{1, at(4, 2, 2), at(4, 2, 2)},
		{1, at(4, 1, 3), at(4, 1, 3)},
		{1, at(4, 1, 2), at(4, 1, 2)},
		{1, at(4, 2, 0), at(4, 1, 2)},
		// An earlier place in a later level does not count.
		{2, at(0, 0, 0), at(4, 1, 2)},
	} {
		add(ref(c.at.from), c.depth, c.at)
		level := s.next(10)
		for i := range s.shards {
			s.shards[i].old = 0
		}
		if o := s.origin(level[0]); len(level) != 1 || o.step != c.want || o.parent != ref(c.want.from) {
			t.Errorf("after %+v: %+v", c, o)
		}
	}

	d := newDone([]int{1})
	for _, c := range []struct {
		state     []uint32
		depth, at uint32
		want      bool
	}{
		{[]uint32{1, 9}, 3, 5, false},
		{[]uint32{2, 9}, 3, 6, true},
		{[]uint32{2, 9}, 3, 4, false},
		{[]uint32{3, 9}, 3, 5, true},
		{[]uint32{3, 9}, 4, 0, true},
		{[]uint32{3, 8}, 4, 0, false},
	} {
		if got := d.before(c.state, c.depth, c.at, nil); got != c.want {
			t.Errorf("%+v: got %v", c, got)
		}
	}
}
