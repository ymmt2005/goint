package check

import (
	"cmp"
	"maps"
	"slices"
	"strconv"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
)

func callText(c exec.Call) string { return exec.Event{Name: c.Action, Args: c.Data}.String() }

// checkCalls checks that a graph has the calls that an explainer finds, one state after another, and the same ones in the same order for each number of workers.
func checkCalls(t *testing.T, p *core.Program) (steps, different int) {
	t.Helper()
	m, err := exec.New(p, exec.Options{Explain: true})
	if err != nil {
		t.Fatal(err)
	}
	x := m.Explainer(new(atomic.Bool))
	_, plain, err := Visit(t.Context(), p, Options{Workers: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, workers := range []int{1, 7} {
		_, g, err := Visit(t.Context(), p, Options{Workers: workers, Calls: "none"})
		if err != nil {
			t.Fatal(err)
		}
		stateOf := func(i uint32) exec.State {
			out := make(exec.State, len(g.Vars))
			for v := range out {
				out[v], _ = g.Value(i, v)
			}
			return out
		}
		if !slices.IsSortedFunc(g.Calls, exec.Call.Compare) {
			t.Errorf("the calls are not sorted: %v", g.Calls)
		}
		used := map[uint32]bool{}
		steps = 0
		for i := range uint32(g.Len()) {
			next, calls := g.Steps(i)
			if got := slices.Compact(slices.Clone(next)); !slices.Equal(got, plain.Next(i)) {
				t.Fatalf("got the states %v after %d, want %v", got, i, plain.Next(i))
			}
			want, got := map[string]bool{}, map[string]bool{}
			if err := x.Calls(Step, stateOf(i), false, func(to exec.State, c exec.Call) {
				c.Action = cmp.Or(c.Action, "none")
				want[text(to)+callText(c)] = true
			}); err != nil {
				t.Fatal(err)
			}
			for j, n := range next {
				got[text(stateOf(n))+callText(g.Calls[calls[j]])] = true
				used[calls[j]] = true
				if j > 0 && n == next[j-1] && calls[j] <= calls[j-1] {
					t.Errorf("after %d, the calls to %d are %v", i, n, calls)
				}
			}
			if !maps.Equal(got, want) || len(next) != len(want) {
				t.Fatalf("after %d: got %v, want %v", i, got, want)
			}
			steps += len(next)
		}
		if len(used) != len(g.Calls) {
			t.Errorf("%d of %d calls are used", len(used), len(g.Calls))
		}
		different = len(g.Calls)
	}
	return steps, different
}

func TestCalls(t *testing.T) {
	steps, many := 0, 0
	for seed := range uint64(300) {
		t.Run(strconv.Itoa(int(seed)), func(t *testing.T) {
			n, calls := checkCalls(t, randomProgram(t, 9000+seed))
			steps += n
			if calls > 2 {
				many++
			}
		})
	}
	t.Logf("%d steps, %d models with more than two calls", steps, many)
	if many < 50 {
		t.Errorf("only %d models have more than two calls", many)
	}
}
