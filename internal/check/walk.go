package check

import (
	"cmp"
	"encoding/binary"
	"errors"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// Walks makes random runs of a spec, for a model with too many states to visit all of them.
//
// A run depends only on the spec, its number and its length: not on how the spec writes a step, and not on how many workers there are.
type Walks struct {
	Vars []string
	// Reads is that of Graph.
	Reads []bool

	program    *core.Program
	explained  *exec.Model
	vars       variables
	known      calls
	name       string
	invariants []int
	// order has the variables by name, for the order of the steps from a state.
	order   []int
	start   []uint32
	walkers []*walker
}

// Walk is a random run from the initial state.
type Walk struct {
	// States has the number of the value of each variable, for each state.
	States [][]uint32
	// Calls has the number of the call that leads to each state but the first.
	Calls []uint32
	// Violated is an invariant that is false in the last state, or 0.
	Violated int
	// Err is a *SpecError, exec.ErrStopped, or that a variable has too many values.
	Err error
	// Possible has the action of each step that was possible in a state of the run, taken or not. A call that the code must refuse is no such step: Refused has the reasons for these.
	Possible, Refused map[string]struct{}
	// Unclear is the first call that could also lead from a state of the run to another one than it did, or to another answer, or nil.
	Unclear *exec.Call
}

type walker struct {
	*Walks
	stop      *atomic.Bool
	worker    *exec.Worker
	explainer *exec.Explainer
	own       *ownCalls
	state     exec.State
	row       []uint32
	next      []after
}

// after is a step from a state. Most are never taken, so nothing keeps their values or calls.
type after struct {
	state exec.State
	call  exec.Call
	hash  uint64
	// number is the same for calls of the steps from one state that the code cannot tell apart.
	number uint32
	// same says that the step changes nothing.
	same bool
}

// NewWalks prepares the runs. invariants are the numbers of the conditions to check in each state, and name is that of a step without an action. The spec must have exactly one initial state. stop makes all runs end soon after it becomes true.
func NewWalks(p *core.Program, invariants []int, name string, stop *atomic.Bool) (*Walks, error) {
	model, err := exec.New(p, exec.Options{})
	if err != nil {
		return nil, err
	}
	explained, err := exec.New(p, exec.Options{Explain: true})
	if err != nil {
		return nil, err
	}
	n := len(model.Vars)
	w := &Walks{program: p, explained: explained, Vars: model.Vars, Reads: make([]bool, n), vars: make(variables, n), name: name, invariants: invariants, order: byName(model.Vars), start: make([]uint32, n)}
	for _, b := range explained.Branches(Step) {
		for _, v := range b.Reads {
			w.Reads[v] = true
		}
	}
	for range runtime.GOMAXPROCS(0) {
		w.walkers = append(w.walkers, &walker{
			Walks: w, stop: stop, worker: model.Worker(stop), explainer: explained.Explainer(stop), own: w.known.share(),
			state: make(exec.State, n), row: make([]uint32, n),
		})
	}
	first := w.walkers[0]
	for _, b := range model.Branches(Init) {
		if err := first.worker.Next(b, nil, func(s exec.State) { w.vars.number(w.start, s, nil, nil) }); err != nil {
			return nil, err
		}
	}
	return w, nil
}

// Call returns the call with a number.
func (w *Walks) Call(n uint32) exec.Call { return w.known.call(n) }

// Idle returns the places of the conditions that never refused a call in any state of the runs so far, although they have a reason for it.
func (w *Walks) Idle() []syntax.Pos { return idle(w.program, w.explained) }

func idle(p *core.Program, explained *exec.Model) []syntax.Pos {
	return slices.DeleteFunc(slices.Clone(p.Refusals), explained.Refuses)
}

// Value returns the value of a variable from its number.
func (w *Walks) Value(variable int, number uint32) value.Value { return w.vars[variable].value(number) }

// Make returns the runs with some numbers, from first on. Each has at most so many steps. A run takes a step that changes nothing only once from each state, and ends early where no other step is left. Only some of its steps are calls that the code must refuse, if there are others.
func (w *Walks) Make(first, runs, length int) []Walk {
	out := make([]Walk, runs)
	var next atomic.Int64
	var wg sync.WaitGroup
	for _, x := range w.walkers {
		wg.Go(func() {
			for i := int(next.Add(1)) - 1; i < runs; i = int(next.Add(1)) - 1 {
				out[i] = x.walk(first+i, length)
			}
		})
	}
	wg.Wait()
	return out
}

func (w *walker) walk(number, length int) Walk {
	random := exec.NewRandom(uint64(number))
	r := Walk{States: [][]uint32{w.start}, Possible: map[string]struct{}{}, Refused: map[string]struct{}{}}
	taken := map[string]bool{}
	for {
		w.row = r.States[len(r.States)-1]
		w.vars.values(w.state, w.row, w.order)
		for _, c := range w.invariants {
			switch ok, err := w.worker.Holds(c, w.state); {
			case err != nil:
				r.Err = w.mistake(&r, c, err, func(x *exec.Explainer) error { return x.Property(c, w.state) })
				return r
			case !ok:
				r.Violated = c
				return r
			}
		}
		if len(r.Calls) == length {
			return r
		}
		if err := w.look(&r); err != nil {
			r.Err = w.mistake(&r, 0, err, nil)
			return r
		}
		w.next = slices.DeleteFunc(w.next, func(a after) bool {
			if !a.same {
				return false
			}
			// This worker has made the run so far, so it knows each call of it.
			call, ok := w.own.known.find(a.hash, a.call)
			return ok && taken[w.key(call)]
		})
		if len(w.next) == 0 {
			return r
		}
		// There can be a thousand wrong calls for each right one, and a run of refusals would come nowhere.
		next := w.next
		if refused, allowed := byRefusal(next); len(refused) > 0 && len(allowed) > 0 {
			if next = allowed; random.Next()%refusalShare == 0 {
				next = refused
			}
		}
		a := next[random.Next()%uint64(len(next))]
		call := w.own.number(a.call)
		if a.same {
			taken[w.key(call)] = true
		}
		row := make([]uint32, len(w.row))
		if !w.vars.number(row, a.state, w.state, w.row) {
			r.Err = errors.New("a variable has more values than goint has numbers for. Choose a smaller limit on the steps")
			return r
		}
		r.States, r.Calls = append(r.States, row), append(r.Calls, call)
	}
}

// refusalShare is how rare a step with a call that the code must refuse is in a random run, where another step is possible, too: one of so many.
const refusalShare = 4

// byRefusal returns the steps with calls that the code must refuse, and the others.
func byRefusal(steps []after) (refused, allowed []after) {
	for _, a := range steps {
		if len(a.call.Refused) > 0 {
			refused = append(refused, a)
		} else {
			allowed = append(allowed, a)
		}
	}
	return refused, allowed
}

// look sets next to the steps from the state, each of them once, in an order that depends only on their values.
func (w *walker) look(r *Walk) error {
	w.next = w.next[:0]
	calls := callTable{}
	err := w.explainer.Calls(Step, w.state, false, func(s exec.State, c exec.Call) {
		c.Action = cmp.Or(c.Action, w.name)
		if len(c.Refused) == 0 {
			r.Possible[c.Action] = struct{}{}
		}
		for _, reason := range c.Refused {
			r.Refused[reason] = struct{}{}
		}
		a := after{state: slices.Clone(s), call: c, hash: hashCall(c)}
		// A refused call is the only one with its data, so only the answers can differ.
		data, hash := c, a.hash
		if c.Answer != nil {
			data.Answer = nil
			hash = hashCall(data)
		}
		a.same = slices.EqualFunc(s, w.state, value.Equal)
		var ok bool
		if a.number, ok = calls.find(hash, data); !ok {
			a.number = uint32(len(w.next))
			calls.add(hash, data, a.number)
		}
		w.next = append(w.next, a)
	})
	if err != nil {
		return err
	}
	slices.SortFunc(w.next, w.compare)
	if w.stop.Load() {
		return exec.ErrStopped
	}
	w.next = slices.CompactFunc(w.next, func(a, b after) bool {
		return a.number == b.number && a.call.Compare(b.call) == 0 && slices.EqualFunc(a.state, b.state, value.Equal)
	})
	if r.Unclear != nil {
		return nil
	}
	seen := make(map[uint32]bool, len(w.next))
	for _, a := range w.next {
		if seen[a.number] {
			r.Unclear = &a.call
			break
		}
		seen[a.number] = true
	}
	return nil
}

func (w *walker) compare(a, b after) int {
	if w.stop.Load() {
		// This ends the sorting soon. There can be millions of steps.
		return 0
	}
	for _, v := range w.order {
		if c := value.Compare(a.state[v], b.state[v]); c != 0 {
			return c
		}
	}
	return a.call.Compare(b.call)
}

// key returns a text for a step that stays in the current state.
func (w *walker) key(call uint32) string {
	b := binary.LittleEndian.AppendUint32(nil, call)
	for _, n := range w.row {
		b = binary.LittleEndian.AppendUint32(b, n)
	}
	return string(b)
}

// mistake returns what went wrong at the end of a run. again runs into it once more, to find its place in the source, or is nil if err has it.
func (w *walker) mistake(r *Walk, condition int, err error, again func(x *exec.Explainer) error) error {
	if err == exec.ErrStopped {
		return err
	}
	if again != nil {
		if m := (*exec.Mistake)(nil); errors.As(again(w.explainer), &m) {
			err = m
		}
	}
	return &SpecError{Property: condition, Err: err, Trace: w.Trace(r)}
}

// Trace returns what a run did.
func (w *Walks) Trace(r *Walk) *Trace {
	t := &Trace{Vars: w.Vars, Steps: [][]exec.Event{nil}}
	for _, row := range r.States {
		s := make([]value.Value, len(row))
		w.vars.values(s, row, w.order)
		t.States = append(t.States, s)
	}
	for _, c := range r.Calls {
		c := w.known.call(c)
		args := slices.Clone(c.Data)
		for i, a := range args {
			// Equal sets can have different texts, and which one came first depends on chance.
			args[i].Value = value.Settle(a.Value)
		}
		t.Steps = append(t.Steps, []exec.Event{{Name: c.Action, Args: args}})
	}
	return t
}
