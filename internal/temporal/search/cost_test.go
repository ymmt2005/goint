package search

import (
	"fmt"
	"math"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// sizes says how large a problem is, in each way that the time and the memory of goint depend on. Each of them can grow without the others.
type sizes struct {
	// The states are in rings of the same length, and a path can start at some states of each. States with many steps have some to the states after the next one.
	states, rings, initial, steps int
	// kinds is how many different steps there are, a multiple of 3, and conditions how many conditions nobody asks for.
	kinds, conditions int
	// These are assumptions: actions that are fair (more than two of them), answers that need a bit each, and strongFair that goint has to avoid one after the other, each of them inside the one before.
	fair, bits, nested int
	// goals is how many things must hold.
	goals int
}

var base = sizes{states: 6000, rings: 10, initial: 100, steps: 1, kinds: 60, conditions: 100, fair: 10, bits: 2, nested: 3, goals: 5}

// grow has a way to make each size larger: four times as large if this means as much more work, and more for those that matter less. A bit doubles the number of nodes, so two more of them are enough.
var grow = []struct {
	name string
	f    func(s *sizes)
}{
	{"states", func(s *sizes) { s.states *= 4 }},
	{"rings", func(s *sizes) { s.rings *= 4 }},
	{"initial", func(s *sizes) { s.initial *= 60 }},
	{"steps", func(s *sizes) { s.steps *= 4 }},
	{"kinds", func(s *sizes) { s.kinds *= 40 }},
	{"conditions", func(s *sizes) { s.conditions *= 40 }},
	{"fair", func(s *sizes) { s.fair *= 20 }},
	{"bits", func(s *sizes) { s.bits += 2 }},
	{"nested", func(s *sizes) { s.nested *= 4 }},
	{"goals", func(s *sizes) { s.goals *= 20 }},
}

// problem returns a graph and a property of these sizes. The property is true, so goint has to look at everything, and to prove it.
func (s sizes) problem() (*temporal.Graph, *temporal.Formula) {
	// The first condition is true once in each round, and all goals need it.
	const round = 0
	count := round + 1
	some := func(n int) func(i int) *temporal.Formula {
		first := count
		count += n
		return func(i int) *temporal.Formula { return temporal.Cond(first + i) }
	}
	fair, asked, answered, can, takes, from, reached := some(s.fair), some(s.bits), some(s.bits), some(s.nested), some(s.nested), some(s.goals), some(s.goals)
	count += s.conditions

	g := &temporal.Graph{}
	// A goal begins at each state of some class. All steps from a state must agree about this.
	const classes = 3
	kind := func(class int, on func(set temporal.Set, add func(f *temporal.Formula))) uint32 {
		set := temporal.NewSet(count)
		add := func(f *temporal.Formula) { set.Add(f.Cond) }
		for i := range s.goals {
			if (class+i)%classes == 0 {
				add(from(i))
			}
		}
		on(set, add)
		g.True = append(g.True, set)
		return uint32(len(g.True) - 1)
	}
	for k := range s.kinds {
		kind(k%classes, func(set temporal.Set, add func(f *temporal.Formula)) {
			for i := range s.fair {
				// Each kind has all but two of them.
				if i != k%s.fair && i != k/s.fair%s.fair {
					add(fair(i))
				}
			}
			for i := range s.bits {
				if k%(i+3) == 0 {
					add(asked(i))
				}
				if k%(i+4) == 1 {
					add(answered(i))
				}
			}
			for i := range s.conditions {
				if (k+i)%2 == 0 {
					set.Add(count - 1 - i)
				}
			}
		})
	}
	// These kinds are there for each class.
	var end uint32
	for class := range classes {
		end = kind(class, func(set temporal.Set, add func(f *temporal.Formula)) {
			set.Add(round)
			for i := range s.goals {
				add(reached(i))
			}
		}) - uint32(class)
	}
	// back has the steps that only strongFair forbids. The first of them never takes what it can, and each other one does so only in the step before it.
	var back []uint32
	for i := range s.nested {
		for class := range classes {
			back = append(back, kind(class, func(_ temporal.Set, add func(f *temporal.Formula)) {
				add(can(i))
				if i+1 < s.nested {
					add(takes(i + 1))
				}
			}))
		}
	}

	length := s.states / s.rings
	for state := range s.states {
		at, first, class := state%length, state-state%length, state%classes
		if state%(s.states/s.initial) == 0 {
			g.Initial = append(g.Initial, uint32(state))
		}
		var steps []uint32
		for i := range s.steps {
			if to := at + 1 + i; to < length {
				steps = append(steps, uint32(first+to), uint32((state+classes*i)%s.kinds))
			}
		}
		if at == length-1 {
			steps = append(steps, uint32(first), end+uint32(class))
		} else if at >= 1 && at <= s.nested {
			steps = append(steps, uint32(first), back[(at-1)*classes+class])
		}
		judge.Add(g, uint32(state%s.kinds), steps...)
	}
	return g, temporal.Implies(temporal.And(
		temporal.Infinitely(temporal.Cond(round)),
		forAll(s.fair, func(i int) *temporal.Formula { return temporal.Infinitely(fair(i)) }),
		forAll(s.bits, func(i int) *temporal.Formula { return temporal.LeadsTo(asked(i), answered(i)) }),
		forAll(s.nested, func(i int) *temporal.Formula { return temporal.StrongFair(can(i), takes(i)) }),
	), temporal.And(
		forAll(s.goals, func(i int) *temporal.Formula {
			return temporal.Implies(from(i), temporal.Always(temporal.Eventually(reached(i))))
		}),
		// For this, goint has to go through all strongFair.
		temporal.Eventually(temporal.Always(temporal.Not(can(s.nested-1)))),
	))
}

// TestCost has the work and the memory for problems in which one or two sizes are large. It must not run at the same time as another test, since TotalAlloc is about the whole process. Other tests show that the answers are right, and this one that nothing makes them much more expensive without somebody who notices it.
func TestCost(t *testing.T) {
	// Each row is about a size, and has two numbers for each size up to this one, in the order of grow, when both are large: how often goint asks whether to stop, and how many MB it takes from the heap in all.
	want := [][][2]float64{
		{{593, 13}},
		{{596, 13}, {154, 4}},
		{{996, 22}, {302, 6}, {297, 6}},
		{{1331, 18}, {345, 5}, {640, 8}, {335, 4}},
		{{658, 13}, {215, 4}, {358, 6}, {399, 5}, {210, 4}},
		{{599, 12}, {154, 3}, {298, 5}, {338, 4}, {210, 4}, {151, 3}},
		{{497, 5}, {140, 3}, {263, 3}, {255, 3}, {734, 18}, {137, 3}, {137, 3}},
		{{1692, 26}, {431, 7}, {919, 12}, {1275, 13}, {484, 11}, {427, 7}, {412, 6}, {427, 7}},
		{{922, 29}, {251, 8}, {387, 10}, {591, 10}, {336, 8}, {238, 7}, {145, 3}, {544, 11}, {238, 7}},
		{{7699, 148}, {1993, 46}, {4870, 96}, {3970, 56}, {2802, 58}, {1967, 43}, {1867, 41}, {5994, 94}, {2118, 50}, {1967, 43}},
	}
	write := func(row [][2]float64) string {
		return strings.NewReplacer(" ", ", ", "[", "{", "]", "}").Replace(fmt.Sprint(row)) + ","
	}
	near := func(a, b, part, more float64) bool { return math.Abs(a-b) <= b*part+more }
	for i, a := range grow {
		var row [][2]float64
		for _, b := range grow[:i+1] {
			s := base
			a.f(&s)
			if a.name != b.name {
				b.f(&s)
			}
			asked, mb := cost(t, s)
			row = append(row, [2]float64{float64(asked), float64(mb)})
		}
		if !slices.EqualFunc(row, want[i], func(a, b [2]float64) bool { return near(a[0], b[0], 0.05, 1) && near(a[1], b[1], 0.2, 2) }) {
			t.Errorf("%s: %s\nwant: %s\nIf there is another amount of work now, compare the time with the version before, and change these numbers", a.name, write(row), write(want[i]))
		}
	}
}

// cost returns how often goint asks whether to stop, and how many MB it takes from the heap.
func cost(t *testing.T, s sizes) (asked int, mb uint64) {
	g, f := s.problem()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	loop, err := Decide(g, f, func(int) error { asked++; return nil })
	if loop != nil || err != nil {
		t.Errorf("%+v: %v, %v", s, loop, err)
	}
	runtime.ReadMemStats(&after)
	return asked, (after.TotalAlloc - before.TotalAlloc) >> 20
}
