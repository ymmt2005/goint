package datafile

import (
	"cmp"
	"fmt"
	"math"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/types"
	"github.com/ymmt2005/goint/internal/value"
)

// mutantsOf returns the mutants that change something that a module uses. The model that a comment names does not matter: it is the one that must break, and any test needs a step that notices.
func mutantsOf(p *resolve.Program, m *resolve.Module, mutants []*mutant.Mutant) (out []*mutant.Mutant) {
	used := p.Uses(m)
	for _, mu := range mutants {
		if slices.ContainsFunc(used, func(u *resolve.Module) bool { return u.Name == mu.Module && u.Pos.File == mu.Pos.File }) {
			out = append(out, mu)
		}
	}
	return out
}

// mutated compiles the actions of the histories with a mutant in the spec.
func mutated(o Options, module string, m *mutant.Mutant) (*core.Program, error) {
	p, err := resolve.LoadWith(o.File, func(path string) ([]byte, error) {
		// No mutant changes an import, so each file has the path of the first time.
		if path == m.Pos.File.Path {
			return []byte(m.Source()), nil
		}
		return o.Read(path)
	})
	if err != nil {
		return nil, err
	}
	main, err := p.Main(module)
	if err != nil {
		return nil, err
	}
	return compile.Module(p, main, []string{initName, stepName}, nil)
}

// noticeAll finds the nearest step for each mutant. The notes name those for which there is none. design has the variables of the module without a mutant, in the order of the graph.
func (p *picker) noticeAll(o Options, module string, design []*core.Var, mutants []*mutant.Mutant) (notes []string, err error) {
	var never, others []string
	for i, m := range mutants {
		name := fmt.Sprintf("%v: the mutant %q", m.Pos, m.Name)
		program, err := mutated(o, module, m)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", name, err)
		}
		// The mutant can use the variables in another order.
		vars := make([]int, len(program.Vars))
		for i, v := range program.Vars {
			vars[i] = slices.IndexFunc(design, func(d *core.Var) bool { return d.Name == v.Name && types.Same(d.Type, v.Type) })
		}
		if len(vars) != len(design) || slices.Contains(vars, -1) {
			others = append(others, m.Name)
			continue
		}
		at, ok, err := p.notice(program, vars)
		if err != nil {
			return nil, err
		}
		if !ok {
			never = append(never, m.Name)
			continue
		}
		p.mutants[at] = append(p.mutants[at], pair{action: mutantAction, x: uint32(i)})
	}
	if len(never) > 0 {
		notes = append(notes, "no step can notice these mutants: "+strings.Join(never, ", "))
	}
	if len(others) > 0 {
		notes = append(notes, "goint cannot look for steps that notice these mutants, since they change which variables there are, or their types: "+strings.Join(others, ", "))
	}
	return notes, nil
}

// watch sets a flag soon after a picker must stop. A single state of a mutant can take longer than anybody waits, and only the evaluator can end that.
func (p *picker) watch(stopped *atomic.Bool) (end func()) {
	done := make(chan struct{})
	var wg sync.WaitGroup
	wg.Go(func() {
		tick := time.NewTicker(20 * time.Millisecond)
		defer tick.Stop()
		for {
			select {
			case <-done:
				return
			case <-tick.C:
				if p.stop() != nil {
					stopped.Store(true)
				}
			}
		}
	})
	return func() {
		close(done)
		wg.Wait()
	}
}

// notice looks for the nearest step that notices a mutant, which is one that the mutant does not allow. It reports whether there is one. vars has the number in the graph for each variable of the mutant.
func (p *picker) notice(program *core.Program, vars []int) (place, bool, error) {
	model, err := exec.New(program, exec.Options{Explain: true})
	if err != nil {
		return 0, false, err
	}
	var best atomic.Uint64
	best.Store(math.MaxUint64)
	var mu sync.Mutex
	var stopped atomic.Bool
	defer p.watch(&stopped)()
	err = p.eachState(runtime.GOMAXPROCS(0), func(int) func(int) (bool, error) {
		x, l := model.Explainer(&stopped), looks{stop: p.stop}
		from := make(exec.State, len(vars))
		var allowed []bool
		// byCall has the steps of the state in the order of their calls. There can be thousands, and as many of the mutant.
		var byCall []int
		return func(i int) (bool, error) {
			if uint64(placeOf(i, 0)) > best.Load() {
				return false, nil
			}
			state := p.order[i]
			for j, v := range vars {
				from[j], _ = p.g.Value(state, v)
			}
			next, calls := p.g.Steps(state)
			allowed = append(allowed[:0], make([]bool, len(next))...)
			byCall = byCall[:0]
			for k := range next {
				byCall = append(byCall, k)
			}
			slices.SortFunc(byCall, func(a, b int) int { return cmp.Compare(calls[a], calls[b]) })
			allow := func(to exec.State, c exec.Call) {
				c.Action = cmp.Or(c.Action, stepName)
				n, ok := slices.BinarySearchFunc(p.g.Calls, c, exec.Call.Compare)
				if !ok {
					return
				}
				first, _ := slices.BinarySearchFunc(byCall, uint32(n), func(k int, call uint32) int { return cmp.Compare(calls[k], call) })
				for _, k := range byCall[first:] {
					if calls[k] != uint32(n) {
						break
					}
					allowed[k] = allowed[k] || p.same(next[k], to, vars)
				}
			}
			// A step that runs into a mistake with the mutant is not allowed, but others can be. To go on after a mistake takes much longer, and few states have one.
			err := x.Calls(check.Step, from, false, allow)
			if err != nil && err != exec.ErrStopped {
				// The only other error is that nothing at all is allowed.
				err = x.Calls(check.Step, from, true, allow)
			}
			if err == exec.ErrStopped {
				return false, cmp.Or(p.stop(), err)
			}
			if k := slices.Index(allowed, false); k >= 0 {
				mu.Lock()
				best.Store(min(best.Load(), uint64(placeOf(i, k))))
				mu.Unlock()
				return false, nil
			}
			return true, l.look()
		}
	})
	at := best.Load()
	return place(at), at != math.MaxUint64, err
}

// same reports whether a state of the graph is one of a model with the variables in another order.
func (p *picker) same(state uint32, other exec.State, vars []int) bool {
	for i, v := range vars {
		if x, _ := p.g.Value(state, v); !value.Equal(x, other[i]) {
			return false
		}
	}
	return true
}
