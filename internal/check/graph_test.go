package check

import (
	"slices"
	"strconv"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// compareStates compares one variable after another, in the order of their names.
func compareStates(vars []string, a, b exec.State) int {
	for _, name := range slices.Sorted(slices.Values(vars)) {
		i := slices.Index(vars, name)
		if c := value.Compare(a[i], b[i]); c != 0 {
			return c
		}
	}
	return 0
}

// compareGraph checks that a graph has the states and steps of the simple search, with several numbers of workers. It returns how many steps there are.
func compareGraph(t *testing.T, p *core.Program) (steps int) {
	t.Helper()
	depth, next, states := reference(t, p)
	initial := 0
	for _, d := range depth {
		if d == 0 {
			initial++
		}
	}
	for _, workers := range []int{1, 2, 7} {
		r, g, err := Visit(t.Context(), p, Options{Workers: workers})
		if err != nil {
			t.Fatal(err)
		}
		if g == nil || g.Len() != len(states) || r.States != len(states) || g.Initial != initial {
			t.Fatalf("got %+v, %+v, want %d states, of which %d are initial", r, g, len(states), initial)
		}
		steps = 0
		stateOf := func(i uint32) exec.State {
			out := make(exec.State, len(g.Vars))
			for v := range out {
				out[v], _ = g.Value(i, v)
			}
			return out
		}
		seen := map[string]bool{}
		for i := range uint32(g.Len()) {
			s := stateOf(i)
			name := text(s)
			if d, ok := depth[name]; !ok || seen[name] || (d == 0) != (int(i) < initial) {
				t.Fatalf("state %d, %s, is wrong here", i, name)
			}
			seen[name] = true
			var after []exec.State
			for _, n := range g.Next(i) {
				after = append(after, stateOf(n))
				if !next[name][text(stateOf(n))] {
					t.Fatalf("no step leads from %s to %s", name, text(stateOf(n)))
				}
				for v := range g.Vars {
					a, x := g.Value(i, v)
					b, y := g.Value(n, v)
					if value.Equal(a, b) != (x == y) {
						t.Fatalf("%v and %v have the numbers %d and %d", a, b, x, y)
					}
				}
			}
			for j := range len(after) - 1 {
				if compareStates(g.Vars, after[j], after[j+1]) >= 0 {
					t.Fatalf("after %s, %s comes before %s", name, text(after[j]), text(after[j+1]))
				}
			}
			if len(after) != len(next[name]) {
				t.Fatalf("%d steps lead from %s, want %d", len(after), name, len(next[name]))
			}
			steps += len(after)
		}
	}
	return steps
}

func TestGraph(t *testing.T) {
	forModels(t, func(t *testing.T, p *core.Program, _ []int) { compareGraph(t, p) })
}

// randomProgram makes a spec, always the same for a seed, and compiles it.
func randomProgram(t *testing.T, seed uint64) *core.Program {
	t.Helper()
	p, main, err := specgen.Load(specgen.NewModel(seed, specgen.Options{Depth: 2, Passed: true, Nested: true}).Files)
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	return program
}

func TestGraphOfRandom(t *testing.T) {
	steps, large := 0, 0
	for seed := range uint64(300) {
		t.Run(strconv.Itoa(int(seed)), func(t *testing.T) {
			n := compareGraph(t, randomProgram(t, 9000+seed))
			steps += n
			if n > 20 {
				large++
			}
		})
	}
	t.Logf("%d steps, %d models with more than 20", steps, large)
	if large < 100 {
		t.Errorf("only %d models have more than 20 steps", large)
	}
}

// TestNoGraph checks that there is no graph if the search did not visit every state.
func TestNoGraph(t *testing.T) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var n: int
  action init = n' = 0
  action step = all { n < 9, n' = n + 1 }
  invariant small = n < 5
}`})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, []string{"small"})
	if err != nil {
		t.Fatal(err)
	}
	for _, o := range []Options{{Invariants: []int{2}}, {MaxStates: 3}, {MaxHeap: 1}} {
		if r, g, err := Visit(t.Context(), program, o); err != nil || r == nil || g != nil {
			t.Errorf("%+v: got %v, %v, %v", o, r, g, err)
		}
	}
	if _, g, err := Visit(t.Context(), program, Options{}); err != nil || g == nil || g.Len() != 10 {
		t.Errorf("without a limit: got %v, %v", g, err)
	}
}

// TestGraphFindsAll has a search that lost an initial state, or takes it for one that comes later. The graph must notice it, since a proof is about the states of the graph only.
func TestGraphFindsAll(t *testing.T) {
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var n: int
  action init = { nondet x = 0.to(9).oneOf() n' = x }
  action step = n' = n
}`})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, lost := range []int{0, 1} {
		_, _, err := runSearch(t.Context(), program, Options{}, func(s *search, _ *Result) error {
			defer func() {
				if got := recover() != nil; got != (lost > 0) {
					t.Errorf("%d states are lost, and the graph notices: %v", lost, got)
				}
			}()
			s.initial -= lost
			_, err := s.graph(t.Context())
			return err
		})
		if err != nil {
			t.Error(err)
		}
	}
}

// TestGraphLimit checks that the memory for the steps counts, too, when all states are known already.
func TestGraphLimit(t *testing.T) {
	const states = 4000
	p, main, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var n: int
  action init = n' = 0
  action step = { nondet x = 0.to(` + strconv.Itoa(states-1) + `).oneOf() n' = x }
}`})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, main, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	// The states need less than 1 MB, and the steps 64 MB.
	r, g, err := Visit(t.Context(), program, Options{MaxHeap: 40_000_000})
	if err != nil || g != nil || r.Limit != HeapLimit || r.States != states {
		t.Errorf("got %+v, %v, %v", r, g != nil, err)
	}
	if r, err := Run(t.Context(), program, Options{MaxHeap: 40_000_000}); err != nil || !r.Complete {
		t.Errorf("without a graph: got %+v, %v", r, err)
	}
}
