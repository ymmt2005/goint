package datafile

import (
	"cmp"
	"context"
	"encoding/binary"
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/report"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/value"
)

// These numbers decide which histories a model gets that is too large to visit. Another one makes every such file out of date.
const (
	// defaultSampleSteps is how many steps the histories have if nobody says something else.
	defaultSampleSteps = 40_000
	// runLength is how many steps a random run has at most.
	runLength = 100
	// groupSize is of how many runs goint keeps one.
	groupSize = 10
	// groupsAtOnce is how many groups goint makes before it chooses from the first of them. A mistake or a false invariant in any of these runs counts, so this is not only about speed.
	groupsAtOnce = 10
	// maxUseless is after how many groups in a row goint stops if it has all of their runs already.
	maxUseless = 100
)

// states has the values of the variables in some states. Two values of a variable are equal if and only if their numbers are.
type states interface {
	Value(state uint32, variable int) (v value.Value, number uint32)
}

// sample has the random runs that goint keeps.
type sample struct {
	walks *check.Walks
	// rows has the states of all runs, with the number of the value of each variable.
	rows  [][]uint32
	runs  []run
	calls []exec.Call
	// numbers has the place in calls for each call of walks.
	numbers map[uint32]uint32
	// had has the runs that are there.
	had   map[string]struct{}
	steps int
	// from is how many runs there were to choose from.
	from int
	// possible has the actions that were possible in a state of any of these, and refused the reasons to refuse a call.
	possible, refused map[string]struct{}
	// unclear is a call that can also lead to another state or answer, or nil.
	unclear *exec.Call
}

func (s *sample) Value(state uint32, variable int) (value.Value, uint32) {
	n := s.rows[state][variable]
	return s.walks.Value(variable, n), n
}

// textOf returns a text that only an equal run has.
func textOf(w *check.Walk) string {
	var b []byte
	for i, row := range w.States {
		if i > 0 {
			b = binary.LittleEndian.AppendUint32(b, w.Calls[i-1])
		}
		for _, n := range row {
			b = binary.LittleEndian.AppendUint32(b, n)
		}
	}
	return string(b)
}

// keep adds a run.
func (s *sample) keep(w *check.Walk) {
	var r run
	for _, row := range w.States {
		r.states, s.rows = append(r.states, uint32(len(s.rows))), append(s.rows, row)
	}
	for _, c := range w.Calls {
		k, ok := s.numbers[c]
		if !ok {
			k = uint32(len(s.calls))
			s.numbers[c], s.calls = k, append(s.calls, s.walks.Call(c))
		}
		r.calls = append(r.calls, k)
	}
	s.runs, s.steps = append(s.runs, r), s.steps+len(w.Calls)
	s.had[textOf(w)] = struct{}{}
}

// sampler chooses from random runs: of each group, it keeps the whole run with the most new pairs of facts for each of its steps.
type sampler struct {
	stop  func() error
	walks *check.Walks
	names []string
	// step is the name of a step without an action.
	step          string
	facts         *facts
	before, after []int
	// actions has a number for each action, and actionOf that of each call.
	actions  map[string]uint32
	actionOf []uint32
	// combinations and pairs have what the runs so far have.
	combinations map[combination]struct{}
	pairs        map[pair]struct{}
	// mutants are those that no run has noticed so far.
	mutants []*mutated
	stopped atomic.Bool
}

// news is what a run has that no earlier one has.
type news struct {
	combinations map[combination]struct{}
	pairs        map[pair]struct{}
	// noticed says for each mutant which step of the run is the first one to notice it, or -1.
	noticed []int
	mutants int
	err     error
}

// violated says that an invariant is false in a state of a run.
type violated struct {
	invariant int
	trace     *check.Trace
}

func (*violated) Error() string { return "an invariant is false" }

// choose returns runs with so many steps, or fewer if the random runs are the same again and again.
func (s *sampler) choose(room int) (*sample, error) {
	out := &sample{walks: s.walks, numbers: map[uint32]uint32{}, had: map[string]struct{}{}, possible: map[string]struct{}{}, refused: map[string]struct{}{}}
	// useless counts the last groups that had nothing new.
	for useless := 0; out.steps < room && useless < maxUseless; {
		// No group gives more than one run, so all of these are needed.
		groups := min(groupsAtOnce, (room-out.steps+runLength-1)/runLength)
		walks := s.walks.Make(out.from, groupSize*groups, runLength)
		if err := s.stop(); err != nil {
			return nil, err
		}
		for i := range walks {
			w := &walks[i]
			if w.Err != nil {
				return nil, w.Err
			}
			if w.Violated != 0 {
				return nil, &violated{w.Violated, s.walks.Trace(w)}
			}
			if out.unclear == nil {
				out.unclear = w.Unclear
			}
			maps.Copy(out.possible, w.Possible)
			maps.Copy(out.refused, w.Refused)
			if err := s.fill(w); err != nil {
				return nil, err
			}
		}
		if len(walks[0].Calls) == 0 {
			// The initial state has no step, so there is only one run.
			return out, nil
		}
		for group := range slices.Chunk(walks, groupSize) {
			if out.steps == room || useless == maxUseless {
				break
			}
			out.from += groupSize
			found := make([]news, len(group))
			var wg sync.WaitGroup
			for i := range group {
				wg.Go(func() { found[i] = s.news(&group[i]) })
			}
			wg.Wait()
			best := -1
			for i, n := range found {
				if n.err != nil {
					return nil, cmp.Or(s.stop(), n.err)
				}
				if _, ok := out.had[textOf(&group[i])]; ok {
					continue
				}
				if best < 0 || better(&group[i], n, &group[best], found[best]) {
					best = i
				}
			}
			if best < 0 {
				useless++
				continue
			}
			useless = 0
			w, n := group[best], found[best]
			if more := room - out.steps; len(w.Calls) > more {
				w.States, w.Calls = w.States[:more+1], w.Calls[:more]
			}
			maps.Copy(s.combinations, n.combinations)
			maps.Copy(s.pairs, n.pairs)
			var left []*mutated
			for i, m := range s.mutants {
				if n.noticed[i] < 0 || n.noticed[i] >= len(w.Calls) {
					left = append(left, m)
				}
			}
			s.mutants = left
			out.keep(&w)
		}
	}
	slices.SortStableFunc(out.runs, func(a, b run) int { return cmp.Compare(len(a.states), len(b.states)) })
	return out, s.stop()
}

// better reports whether goint keeps a run v and not w. One that is the first to notice a mutant counts more than all pairs.
func better(v *check.Walk, n news, w *check.Walk, m news) bool {
	return cmp.Or(cmp.Compare(n.mutants, m.mutants), cmp.Compare(len(n.pairs)*len(w.Calls), len(m.pairs)*len(v.Calls)), cmp.Compare(len(v.Calls), len(w.Calls))) > 0
}

// fill takes the values of a run apart into facts, so that news can read them from several goroutines.
func (s *sampler) fill(w *check.Walk) error {
	l := looks{stop: s.stop}
	for i, c := range w.Calls {
		if err := l.look(); err != nil {
			return err
		}
		for int(c) >= len(s.actionOf) {
			n := uint32(len(s.actionOf))
			action := s.walks.Call(n).Action
			if _, ok := s.actions[action]; !ok {
				s.actions[action] = uint32(len(s.actions))
			}
			s.actionOf = append(s.actionOf, s.actions[action])
		}
		if err := s.facts.fillCall(&l, c, s.walks.Call(c)); err != nil {
			return err
		}
		for _, v := range s.before {
			n := w.States[i][v]
			if err := s.facts.fill(&l, part{uint32(v), n}, s.names[v], s.names[v], s.walks.Value(v, n)); err != nil {
				return err
			}
		}
		for _, v := range s.after {
			n := w.States[i+1][v]
			if err := s.facts.fill(&l, part{uint32(len(s.names) + v), n}, s.names[v], s.names[v]+"'", s.walks.Value(v, n)); err != nil {
				return err
			}
		}
	}
	return nil
}

func (s *sampler) news(w *check.Walk) news {
	out := news{combinations: map[combination]struct{}{}, pairs: map[pair]struct{}{}}
	l := looks{stop: s.stop}
	vars := uint32(len(s.names))
	var parts []part
	for i, c := range w.Calls {
		parts = append(parts[:0], part{2 * vars, c})
		for _, v := range s.after {
			parts = append(parts, part{vars + uint32(v), w.States[i+1][v]})
		}
		for _, v := range s.before {
			parts = append(parts, part{uint32(v), w.States[i][v]})
		}
		for j, a := range parts {
			for _, b := range parts[j:] {
				if out.err = l.look(); out.err != nil {
					return out
				}
				q := combination{s.actionOf[c], a, b}
				if _, ok := s.combinations[q]; ok {
					continue
				}
				if _, ok := out.combinations[q]; ok {
					continue
				}
				out.combinations[q] = struct{}{}
				if out.err = s.facts.pairs(&l, q, func(p pair) {
					if _, ok := s.pairs[p]; !ok {
						out.pairs[p] = struct{}{}
					}
				}); out.err != nil {
					return out
				}
			}
		}
	}
	for _, m := range s.mutants {
		at := -1
		if at, out.err = s.notices(m, w); out.err != nil {
			return out
		}
		if out.noticed = append(out.noticed, at); at >= 0 {
			out.mutants++
		}
	}
	return out
}

// notices returns the first step of a run that notices a mutant, or -1: with it, the step is not there, or has another answer, or the code need not refuse the call.
func (s *sampler) notices(m *mutated, w *check.Walk) (int, error) {
	x := m.model.Explainer(&s.stopped)
	from, next := make(exec.State, len(m.vars)), make(exec.State, len(m.vars))
	for i, c := range w.Calls {
		for j, v := range m.vars {
			from[j], next[j] = s.walks.Value(v, w.States[i][v]), s.walks.Value(v, w.States[i+1][v])
		}
		call, allowed := s.walks.Call(c), false
		if err := allows(x, from, func(to exec.State, d exec.Call) {
			d.Action = cmp.Or(d.Action, s.step)
			allowed = allowed || d.CompareData(call) == 0 && sameAnswer(d, call) && slices.EqualFunc(to, next, value.Equal)
		}); err != nil {
			return 0, err
		}
		if !allowed {
			return i, nil
		}
	}
	return -1, nil
}

// newSampler prepares the choice for a spec. design has its variables, with some names.
func newSampler(stop func() error, program *core.Program, invariants []int, names []string, step string, mutants []*mutated) (s *sampler, end func(), err error) {
	s = &sampler{step: step, stop: stop, names: names, facts: emptyFacts(len(names)), actions: map[string]uint32{}, combinations: map[combination]struct{}{}, pairs: map[pair]struct{}{}, mutants: mutants}
	end = watch(stop, &s.stopped)
	if s.walks, err = check.NewWalks(program, invariants, step, &s.stopped); err != nil {
		end()
		return nil, nil, cmp.Or(stop(), err)
	}
	s.before, s.after = sides(s.walks.Reads)
	return s, end, nil
}

// notes says what the user should know about the runs.
func (s *sampler) notes(out *sample, others []string) (notes []string) {
	if len(s.mutants) > 0 {
		var names []string
		for _, m := range s.mutants {
			names = append(names, m.name)
		}
		notes = append(notes, "none of these histories notices these mutants: "+strings.Join(names, ", "))
	}
	for _, c := range out.calls {
		if len(c.Refused) == 0 {
			delete(out.possible, c.Action)
		}
		for _, reason := range c.Refused {
			delete(out.refused, reason)
		}
	}
	if len(out.possible) > 0 {
		notes = append(notes, "these actions were possible, but no history has them: "+strings.Join(slices.Sorted(maps.Keys(out.possible)), ", "))
	}
	if len(out.refused) > 0 {
		notes = append(notes, "the code must refuse calls for these reasons, but no history has such a call: "+strings.Join(slices.Sorted(maps.Keys(out.refused)), ", "))
	}
	if len(others) > 0 {
		notes = append(notes, otherMutants(others))
	}
	if out.unclear != nil {
		notes = append(notes, unclearCall(*out.unclear))
	}
	return notes
}

// sampled makes the histories of a model that is too large to visit.
func sampled(ctx context.Context, p *resolve.Program, m *resolve.Module, program *core.Program, invariants []int, mutants []*mutant.Mutant, o Options, names []string, marks *marks) (*Data, error) {
	w, end := newWriter(ctx, o)
	defer end()
	compiled, others, err := compileMutants(o, m.Name, program.Vars, mutantsOf(p, m, mutants))
	if err != nil {
		return nil, err
	}
	s, rest, err := newSampler(w.stop, program, invariants, names, o.step, compiled)
	if err != nil {
		return nil, err
	}
	defer rest()
	out, err := s.choose(cmp.Or(o.MaxSteps, defaultSampleSteps))
	if err != nil {
		return nil, err
	}
	if err := checkCalls(m, o.step, out.calls, len(out.possible) > 0); err != nil {
		return nil, err
	}
	w.sample = out.from
	text, err := w.file("histories", "the histories", func() { w.runs(out, out.calls, names, -1, out.runs) })
	if err != nil {
		return nil, err
	}
	return &Data{
		JSON:    text,
		Summary: fmt.Sprintf("%s with %s, from random runs", countHistories(len(out.runs)), report.Count(out.steps, "step")),
		Notes:   append(s.notes(out, others), marks.notes(s.walks.Idle())...),
		Warning: out.warning(),
	}, nil
}

// warning says that the histories are not what a smaller model gets.
func (s *sample) warning() string {
	return fmt.Sprintf("The model is too large to choose from all of its steps. These histories are %s, chosen from %d.\nWhat happens only in other runs is not tested.", report.Count(len(s.runs), "random run"), s.from)
}
