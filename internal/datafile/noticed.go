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
		if slices.ContainsFunc(used, func(u *resolve.Module) bool { return u.Name == mu.Module && u.Pos.File.Path == mu.Pos.File.Path }) {
			out = append(out, mu)
		}
	}
	return out
}

// mutated is a spec with a mutant in it.
type mutated struct {
	name  string
	model *exec.Model
	// vars has the number in the design for each variable. The mutant can use them in another order.
	vars []int
}

// compileMutants returns the specs with the mutants. others are the names of those that change which variables there are. design has the variables of the module without a mutant.
func compileMutants(o Options, module string, design []*core.Var, mutants []*mutant.Mutant) (all []*mutated, others []string, err error) {
	for _, m := range mutants {
		program, err := withMutant(o, module, m)
		if err != nil {
			return nil, nil, fmt.Errorf("%v: the mutant %q: %w", m.Pos, m.Name, err)
		}
		vars := make([]int, len(program.Vars))
		for i, v := range program.Vars {
			vars[i] = slices.IndexFunc(design, func(d *core.Var) bool { return d.Name == v.Name && types.Same(d.Type, v.Type) })
		}
		if len(vars) != len(design) || slices.Contains(vars, -1) {
			others = append(others, m.Name)
			continue
		}
		model, err := exec.New(program, exec.Options{Explain: true})
		if err != nil {
			return nil, nil, err
		}
		all = append(all, &mutated{m.Name, model, vars})
	}
	return all, others, nil
}

func otherMutants(names []string) string {
	return "goint cannot look for steps that notice these mutants, since they change which variables there are, or their types: " + strings.Join(names, ", ")
}

// withMutant compiles the actions of the histories with a mutant in the spec.
func withMutant(o Options, module string, m *mutant.Mutant) (*core.Program, error) {
	p, err := resolve.LoadWith(o.File, mutant.WithMarks(func(path string) ([]byte, error) {
		// No mutant changes an import, so each file has the path of the first time.
		if path == m.Pos.File.Path {
			return []byte(m.SourceForMarks()), nil
		}
		return o.Read(path)
	}))
	if err != nil {
		return nil, err
	}
	main, err := p.Main(module)
	if err != nil {
		return nil, err
	}
	return compile.Module(p, main, []string{o.init, o.step}, nil)
}

// noticeAll finds the nearest step for each mutant. The notes name those for which there is none. design has the variables of the module without a mutant, in the order of the graph.
func (p *picker) noticeAll(o Options, module string, design []*core.Var, mutants []*mutant.Mutant) (notes []string, err error) {
	all, others, err := compileMutants(o, module, design, mutants)
	if err != nil {
		return nil, err
	}
	var never []string
	for i, m := range all {
		at, ok, err := p.notice(m)
		if err != nil {
			return nil, err
		}
		if !ok {
			never = append(never, m.name)
			continue
		}
		p.mutants[at] = append(p.mutants[at], pair{action: mutantAction, x: uint32(i)})
	}
	if len(never) > 0 {
		notes = append(notes, "no step can notice these mutants: "+strings.Join(never, ", "))
	}
	if len(others) > 0 {
		notes = append(notes, otherMutants(others))
	}
	return notes, nil
}

// watch sets a flag soon after stop returns an error. A single state can take longer than anybody waits, and only the evaluator can end that.
func watch(stop func() error, stopped *atomic.Bool) (end func()) {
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
				if stop() != nil {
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

// notice looks for the nearest step that notices a mutant: with it, the step is not there, or has another answer, or the code need not refuse the call. It reports whether there is one.
func (p *picker) notice(m *mutated) (place, bool, error) {
	vars := m.vars
	var best atomic.Uint64
	best.Store(math.MaxUint64)
	var mu sync.Mutex
	var stopped atomic.Bool
	defer watch(p.stop, &stopped)()
	err := p.eachState(runtime.GOMAXPROCS(0), func(int) func(int) (bool, error) {
		x, l := m.model.Explainer(&stopped), looks{stop: p.stop}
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
				c.Action = cmp.Or(c.Action, p.step)
				n, ok := slices.BinarySearchFunc(p.g.Calls, c, exec.Call.CompareData)
				if !ok {
					return
				}
				first, _ := slices.BinarySearchFunc(byCall, p.data[n], func(k int, data uint32) int { return cmp.Compare(p.data[calls[k]], data) })
				for _, k := range byCall[first:] {
					if p.data[calls[k]] != p.data[n] {
						break
					}
					allowed[k] = allowed[k] || sameAnswer(p.g.Calls[calls[k]], c) && p.same(next[k], to, vars)
				}
			}
			if err := allows(x, from, allow); err != nil {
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

// allows calls yield for each step that a mutant allows from a state. The only error is exec.ErrStopped.
func allows(x *exec.Explainer, from exec.State, yield func(to exec.State, c exec.Call)) error {
	// A step that runs into a mistake with the mutant is not allowed, but others can be. To go on after a mistake takes much longer, and few states have one.
	err := x.Calls(check.Step, from, false, yield)
	if err != nil && err != exec.ErrStopped {
		// The only other error is that nothing at all is allowed.
		err = x.Calls(check.Step, from, true, yield)
	}
	if err == exec.ErrStopped {
		return err
	}
	return nil
}

// sameAnswer reports whether two calls with the same data must get the same answer. For a refusal, the reasons do not matter, since a test need not look at them.
func sameAnswer(a, b exec.Call) bool {
	if r := len(a.Refused) > 0; r || len(b.Refused) > 0 {
		return r == (len(b.Refused) > 0)
	}
	return a.Answer == nil && b.Answer == nil || a.Answer != nil && b.Answer != nil && value.Equal(a.Answer, b.Answer)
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
