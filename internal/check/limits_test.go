package check

import (
	"runtime"
	"slices"
	"strings"
	"testing"
)

const counting = `module main { var n: int
  action init = n' = 0
  action step = all { n < 9, n' = n + 1 }
  action never = all { n > 9, n' = n }
  action stay = n' = n
  val small = n < 3
  val two = n == 2
  val three = n == 3
  val ten = n == 10 }`

// TestLimitLosesNothing checks that a search that stops at MaxStates also looks at the states that it has found last.
func TestLimitLosesNothing(t *testing.T) {
	const src = `module main { var n: int
  var m: int
  action init = all { n' = 0, m' = 0 }
  action step = { nondet i = 1.to(1000).oneOf() all { n' = n + 1, m' = i } }
  action many = { nondet i = 1.to(1000).oneOf() all { n' = 1, m' = i } }
  val low = n < 2
  val zero = n < 1
  val two = n == 2
  val fine = 1 / (2 - n) > -1 }`
	for _, workers := range []int{1, 4} {
		// The first step leads to 1000 states, and the second one to 1000 others.
		spec, names := flat(t, src, "init", "step", "low", "two", "fine")
		o := Options{Init: names[0], Step: names[1], Invariants: names[2:3], Observations: names[3:4], MaxStates: 1500, Workers: workers}
		r, err := Run(t.Context(), spec, o)
		if err != nil {
			t.Fatal(err)
		}
		if tr := r.Violated[names[2]]; tr == nil || len(tr.States) != 3 || len(tr.Steps) != 3 || r.Reached[names[3]] == nil {
			t.Errorf("%+v", r)
		}
		if r.Complete || r.Depth != 2 || r.States <= 1500 || r.States > 1500+workers {
			t.Errorf("%d states, depth %d, complete %v", r.States, r.Depth, r.Complete)
		}
		o.Invariants = names[4:5]
		if _, err := Run(t.Context(), spec, o); err == nil || !strings.Contains(err.Error(), "Division by zero") {
			t.Errorf("got %v", err)
		}

		spec, names = flat(t, src, "many", "step", "zero")
		r, err = Run(t.Context(), spec, Options{Init: names[0], Step: names[1], Invariants: names[2:3], MaxStates: 500, Workers: workers})
		if err != nil || r.Violated[names[2]] == nil || r.Depth != 0 {
			t.Errorf("too many initial states: %+v, %v", r, err)
		}
	}
}

// TestMaxHeap checks that a search that stops at MaxHeap also looks at what it has found.
func TestMaxHeap(t *testing.T) {
	const src = `module main { var n: int
  action init = any { n' = 7, n' = 0 }
  action step = n' = n + 1
  val small = n < 5
  val nat = n >= 0 }`
	runtime.GC()
	spec, names := flat(t, src, "init", "step", "small", "nat")
	// The heap has more than one byte, so the first state ends the search.
	o := Options{Init: names[0], Step: names[1], Invariants: names[2:3], MaxHeap: 1}
	r, err := Run(t.Context(), spec, o)
	if err != nil || r.Violated[names[2]] == nil || r.Complete || r.Limit != HeapLimit || r.States != 1 {
		t.Errorf("got %+v, %v", r, err)
	}
	o.Invariants = names[3:]
	r, err = Run(t.Context(), spec, o)
	if err != nil || len(r.Violated) > 0 || r.Complete || r.Limit != HeapLimit || r.States != 1 {
		t.Errorf("got %+v, %v", r, err)
	}
	o.MaxHeap, o.MaxStates = 1<<40, 100
	r, err = Run(t.Context(), spec, o)
	if err != nil || r.Complete || r.Limit != StatesLimit {
		t.Errorf("got %+v, %v", r, err)
	}
	// If there are no new states, the search is complete with any heap.
	o = Options{Init: names[0], Step: names[0], MaxHeap: 1 << 40}
	r, err = Run(t.Context(), spec, o)
	if err != nil || !r.Complete || r.Limit != NoLimit || r.States != 2 {
		t.Errorf("got %+v, %v", r, err)
	}
}

// TestOptions checks what ends a search, and whether it says that a step was possible.
func TestOptions(t *testing.T) {
	for _, c := range []struct {
		name, step            string
		set                   func(o *Options, small, two, three, ten string)
		states, depth         int
		complete, stepped     bool
		progress              []int
		violated, reachedSize int
	}{
		{"no limit", "step", func(o *Options, _, _, _, _ string) {}, 10, 9, true, true, []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0, 0},
		{"steps", "step", func(o *Options, _, _, _, _ string) { o.MaxSteps = 2 }, 3, 2, false, true, []int{1, 2, 3}, 0, 0},
		{"a violation at the limit", "step", func(o *Options, small, _, _, _ string) { o.MaxSteps, o.Invariants = 3, []string{small} },
			4, 3, false, true, []int{1, 2, 3}, 1, 0},
		{"a violation after the limit", "step", func(o *Options, small, _, _, _ string) { o.MaxSteps, o.Invariants = 2, []string{small} },
			3, 2, false, true, []int{1, 2, 3}, 0, 0},
		{"the first of two observations", "step", func(o *Options, _, two, three, _ string) {
			o.StopWhenReached, o.Observations = true, []string{three, two}
		}, 3, 2, false, true, []int{1, 2}, 0, 1},
		{"an observation without stopping", "step", func(o *Options, _, two, _, ten string) { o.Observations = []string{two, ten} },
			10, 9, true, true, []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0, 1},
		{"stopping without anything reached", "step", func(o *Options, _, _, _, ten string) {
			o.StopWhenReached, o.Observations = true, []string{ten}
		}, 10, 9, true, true, []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0, 0},
		{"a violation and an observation in one state", "step", func(o *Options, small, _, three, _ string) {
			o.StopWhenReached, o.Observations, o.Invariants = true, []string{three}, []string{small}
		}, 4, 3, false, true, []int{1, 2, 3}, 1, 1},
		{"no step", "never", func(o *Options, _, _, _, _ string) {}, 1, 0, true, false, []int{1}, 0, 0},
		{"a step that changes nothing", "stay", func(o *Options, _, _, _, _ string) {}, 1, 0, true, true, []int{1}, 0, 0},
	} {
		t.Run(c.name, func(t *testing.T) {
			spec, names := flat(t, counting, "init", c.step, "small", "two", "three", "ten")
			for _, workers := range []int{1, 4} {
				var progress []int
				o := Options{Init: names[0], Step: names[1], Workers: workers, Progress: func(states, steps int) {
					if steps != len(progress) {
						t.Errorf("progress after %d steps, want %d", steps, len(progress))
					}
					progress = append(progress, states)
				}}
				c.set(&o, names[2], names[3], names[4], names[5])
				r, err := Run(t.Context(), spec, o)
				if err != nil {
					t.Fatal(err)
				}
				if r.States != c.states || r.Depth != c.depth || r.Complete != c.complete || r.Stepped != c.stepped ||
					len(r.Violated) != c.violated || len(r.Reached) != c.reachedSize || !slices.Equal(progress, c.progress) {
					t.Errorf("with %d workers: %+v, progress %v", workers, r, progress)
				}
			}
		})
	}
}
