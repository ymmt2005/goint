package check

import (
	"errors"
	"runtime"
	"slices"
	"strconv"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// walksOf compares runs with those that take the same random steps in the complete graph. It returns how many steps they have, and how many runs end early.
func walksOf(t *testing.T, p *core.Program, runs, length int) (steps, early int) {
	t.Helper()
	_, g, err := Visit(t.Context(), p, Options{Calls: "step"})
	if err != nil {
		t.Fatal(err)
	}
	if g.Initial != 1 {
		return 0, 0
	}
	for _, workers := range []int{1, 5} {
		before := runtime.GOMAXPROCS(workers)
		w, err := NewWalks(p, nil, "step", new(atomic.Bool))
		runtime.GOMAXPROCS(before)
		if err != nil {
			t.Fatal(err)
		}
		if !slices.Equal(w.Reads, g.Reads) || !slices.Equal(w.Vars, g.Vars) {
			t.Fatalf("got the variables %v, %v, want %v, %v", w.Vars, w.Reads, g.Vars, g.Reads)
		}
		// The numbers of the runs decide, and not when goint makes them.
		all := append(w.Make(0, 3, length), w.Make(3, runs-3, length)...)
		steps, early = 0, 0
		for n, r := range all {
			if r.Err != nil || r.Violated != 0 {
				t.Fatalf("run %d: got %v, %d", n, r.Err, r.Violated)
			}
			random := exec.NewRandom(uint64(n))
			at, taken := uint32(0), map[[2]int]bool{}
			unclear := ""
			for i := 0; ; i++ {
				for v := range g.Vars {
					if want, _ := g.Value(at, v); !value.Equal(w.Value(v, r.States[i][v]), want) {
						t.Fatalf("run %d, state %d: %s is %v, want %v", n, i, g.Vars[v], w.Value(v, r.States[i][v]), want)
					}
				}
				next, calls := g.Steps(at)
				var left []int
				for k := range next {
					if next[k] != at || !taken[[2]int{int(at), k}] {
						left = append(left, k)
					}
					if i < length && unclear == "" && slices.Contains(calls[:k], calls[k]) {
						unclear = g.Calls[calls[k]].Action
					}
				}
				if i == length || len(left) == 0 {
					if len(r.Calls) != i || len(r.States) != i+1 {
						t.Fatalf("run %d has %d steps, want %d", n, len(r.Calls), i)
					}
					if i < length {
						early++
					}
					break
				}
				k := left[random.Next()%uint64(len(left))]
				taken[[2]int{int(at), k}] = true
				if i == len(r.Calls) || w.Call(r.Calls[i]).Compare(g.Calls[calls[k]]) != 0 {
					t.Fatalf("run %d: step %d is wrong", n, i)
				}
				at = next[k]
				steps++
			}
			if (r.Unclear != nil) != (unclear != "") || r.Unclear != nil && r.Unclear.Action != unclear {
				t.Fatalf("run %d: got the unclear call %v, want one of %q", n, r.Unclear, unclear)
			}
		}
	}
	return steps, early
}

func TestWalks(t *testing.T) {
	steps, early := 0, 0
	for seed := range uint64(300) {
		t.Run(strconv.Itoa(int(seed)), func(t *testing.T) {
			s, e := walksOf(t, randomProgram(t, 9000+seed), 12, 15)
			steps, early = steps+s, early+e
		})
	}
	t.Logf("%d steps, and %d runs that end early", steps, early)
	if steps < 10_000 || early < 100 {
		t.Error("too few of them")
	}
}

// TestWalkMemory checks that the runs keep only the values of the steps that they take, and not of all others that were possible.
func TestWalkMemory(t *testing.T) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var db: int -> int
  action init = db' = Map()
  action step = { nondet k = 1.to(9).oneOf() nondet v = 1.to(9).oneOf() db' = db.put(k, v) }
}`})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	w, err := NewWalks(program, nil, "step", new(atomic.Bool))
	if err != nil {
		t.Fatal(err)
	}
	w.Make(0, 5, 100)
	if n := w.vars[0].vals.n; n > 501 {
		t.Errorf("%d values for 500 steps", n)
	}
}

// TestWalkEnds checks what ends a run besides its length.
func TestWalkEnds(t *testing.T) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var n: int
  action init = n' = 0
  action add(k) = n' = n + k
  action broken = all { n == 7, n' = 1 / (n - 7) }
  action step = any { { nondet k = Set(1, 3).oneOf() add(k) }, broken }
  invariant small = n < 5
  invariant whole = if (n == 4) 1 / (n - 4) > 0 else true
}`})
	if err != nil {
		t.Fatal(err)
	}
	for _, invariant := range []string{"", "small", "whole"} {
		var invariants []string
		var conditions []int
		if invariant != "" {
			invariants, conditions = []string{invariant}, []int{2}
		}
		program, err := compile.Module(p, main, []string{"init", "step"}, invariants)
		if err != nil {
			t.Fatal(err)
		}
		w, err := NewWalks(program, conditions, "step", new(atomic.Bool))
		if err != nil {
			t.Fatal(err)
		}
		found := map[string]int{}
		for i, r := range w.Make(0, 50, 9) {
			got := "length"
			if e := (*SpecError)(nil); errors.As(r.Err, &e) {
				if m := (*exec.Mistake)(nil); !errors.As(e.Err, &m) || len(e.Trace.States) != len(r.States) || len(e.Trace.Steps) != len(r.States) {
					t.Errorf("run %d with %q: got %v with the trace %v", i, invariant, e.Err, e.Trace)
				}
				got = "mistake in " + strconv.Itoa(e.Property)
			} else if r.Violated != 0 {
				got = "violation of " + strconv.Itoa(r.Violated)
			}
			want := "length"
			for j, s := range r.States {
				if want != "length" {
					t.Errorf("run %d with %q goes on to state %d", i, invariant, j)
				}
				switch n, _ := strconv.Atoi(w.Value(0, s[0]).String()); {
				case invariant == "small" && n >= 5:
					want = "violation of 2"
				case invariant == "whole" && n == 4:
					want = "mistake in 2"
				case n == 7 && j < 9:
					want = "mistake in 0"
				}
			}
			if got != want || want == "length" && len(r.Calls) != 9 {
				t.Errorf("run %d with %q: got %s after %d steps, want %s", i, invariant, got, len(r.Calls), want)
			}
			found[got]++
		}
		if len(found) < map[string]int{"": 2, "small": 1, "whole": 2}[invariant] {
			t.Errorf("with %q: got only %v", invariant, found)
		}
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	var stop atomic.Bool
	w, err := NewWalks(program, nil, "step", &stop)
	if err != nil {
		t.Fatal(err)
	}
	stop.Store(true)
	for _, r := range w.Make(0, 5, 9) {
		if r.Err != exec.ErrStopped {
			t.Errorf("after a stop: got %+v", r)
		}
	}
}

// TestWalkNumbers checks that a run ends when there is no number left for another value.
func TestWalkNumbers(t *testing.T) {
	defer func(m uint32) { maxNumbers = m }(maxNumbers)
	p, err := program(t, "module main { var x: int action init = x' = 0 action step = x' = x + 1 }")
	if err != nil {
		t.Fatal(err)
	}
	maxNumbers = 5
	w, err := NewWalks(p, nil, "step", new(atomic.Bool))
	if err != nil {
		t.Fatal(err)
	}
	if r := w.Make(0, 1, 9)[0]; r.Err == nil || len(r.States) != 5 {
		t.Errorf("got %d states, %v", len(r.States), r.Err)
	}
}
