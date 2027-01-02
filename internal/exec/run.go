package exec

import (
	"slices"
	"sync/atomic"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

// Runner runs tests and simulations. An action takes one random way there. It chooses as quint test and quint run do:
//
//   - any{} tries its parts in a random order, and takes the first one that is possible.
//   - nondet takes a random element. If the rest is not possible with it, nondet tries the others, unless the set is too large.
//   - Nothing else goes back to an earlier choice. If all{} has an any{} in it and a later part is false, all of it is false.
type Runner struct {
	w *Worker
	// state is where a simulation is. It is nil before the initial action.
	state State
	// at is its number, or 0 if nothing has read it.
	at uint64
}

// RunTrace is what a run did.
type RunTrace struct {
	// States are the states after each step. A variable is nil if the test does not set it.
	States []State
	// Steps has the actions and choices that led to each state.
	Steps [][]Event
	// Messages are those of q::debug, also from choices that turned out to be impossible.
	Messages []Message
}

// Message is what q::debug says. A definition without parameters keeps its value, so it has only one for each state, as in Quint. If it reads no variable, it has only one in all, and in Quint only a pure val does that.
type Message struct {
	Text  string
	Value value.Value
	// State is the number of the state that the run was going to, or of the one in which it evaluated a property.
	State int
}

// say adds a message to the trace, if there is one.
func (w *Worker) say(text string, v value.Value) {
	if w.trace == nil {
		return
	}
	state := len(w.trace.States)
	if w.looks {
		state--
	}
	w.trace.Messages = append(w.trace.Messages, Message{text, value.Settle(v), state})
}

// Runner returns a runner of a model with the option Runs. It stops soon after stop becomes true.
func (m *Model) Runner(stop *atomic.Bool) *Runner { return &Runner{w: m.Worker(stop)} }

// Run runs a condition as a test, starting without a state. The same seed gives the same choices on every system. random says whether there was any choice.
func (r *Runner) Run(condition int, seed uint64) (ok, random bool, trace *RunTrace, err error) {
	w := r.w
	w.start(seed)
	fn := w.m.conditions[condition]
	err = w.in(nil, func() {
		w.poll()
		ok = fn.run(w, w.push(fn.slots))
		if w.trace != nil {
			// The state after the last action. It is there also if fail made the run false. A nondet or an any around the action has taken it back then.
			w.record()
		}
	})
	return ok && err == nil, w.random.used, w.trace, err
}

// Begin starts a simulation without a state. The same seed gives the same choices on every system.
func (r *Runner) Begin(seed uint64) {
	r.w.start(seed)
	r.state, r.at = nil, 0
}

// Do runs an action. If it is possible, the simulation goes on in the state that it makes. A variable that the action does not set is nil there. As in Quint, that is a
// mistake only if something reads it.
func (r *Runner) Do(condition int) (ok bool, err error) {
	w := r.w
	w.notes, w.since = w.notes[:0], 0
	fn := w.m.conditions[condition]
	err = r.in(func() {
		// The loop over the steps can be long.
		w.poll()
		if ok = fn.run(w, w.push(fn.slots)); ok && w.trace != nil {
			w.record()
		}
	})
	if err != nil || !ok {
		return false, err
	}
	// The old state has room for the next one.
	free := r.state
	if free == nil {
		free = make(State, len(w.next))
	}
	r.state, w.next, r.at = w.next, free, 0
	return true, nil
}

// in runs f in the state of the simulation. The properties and the next step share the values of the definitions there.
func (r *Runner) in(f func()) error {
	return r.w.in(r.state, func() {
		if r.at == 0 {
			r.at = r.w.at
		}
		r.w.at = r.at
		f()
	})
}

// Holds evaluates a property in the state of the simulation.
func (r *Runner) Holds(condition int) (ok bool, err error) {
	w := r.w
	w.notes, w.since = w.notes[:0], 0
	w.looks = true
	defer func() { w.looks = false }()
	fn := w.m.conditions[condition]
	err = r.in(func() { ok = truth(fn.value.run(w, w.push(fn.slots))) })
	return ok && err == nil, err
}

// State is where the simulation is. It is valid until the next call of Do.
func (r *Runner) State() State { return r.state }

// Trace is what the simulation did so far. It is nil if the model does not explain.
func (r *Runner) Trace() *RunTrace { return r.w.trace }

func (w *Worker) start(seed uint64) {
	w.random = Random{state: seed}
	w.notes, w.since, w.trace = w.notes[:0], 0, nil
	if w.m.Explain {
		w.trace = &RunTrace{}
	}
}

// Random is the random generator SplitMix64. It is here so that a seed gives the same run with every version of Go.
type Random struct {
	state uint64
	used  bool
}

// NewRandom returns a generator. The same seed gives the same numbers on every system.
func NewRandom(seed uint64) *Random { return &Random{state: seed} }

// Next returns the next number.
func (s *Random) Next() uint64 {
	s.used = true
	s.state += 0x9e3779b97f4a7c15
	x := s.state
	x = (x ^ x>>30) * 0xbf58476d1ce4e5b9
	x = (x ^ x>>27) * 0x94d049bb133111eb
	return x ^ x>>31
}

// shift goes on to the state that the last action made.
func (w *Worker) shift() {
	if w.trace != nil {
		w.record()
	}
	w.begin(slices.Clone(w.next))
	clear(w.next)
}

// record adds the next state to the trace. In a test, there is none if no action set a variable, as after a fail.
func (w *Worker) record() {
	if w.m.Tests && !slices.ContainsFunc(w.next, func(v value.Value) bool { return v != nil }) {
		return
	}
	s := slices.Clone(w.next)
	for i, v := range s {
		s[i] = value.Settle(v)
	}
	w.trace.States = append(w.trace.States, s)
	w.trace.Steps = append(w.trace.Steps, w.done())
	w.since = len(w.notes)
}

// moment is where a run is, so that it can go back there.
type moment struct {
	cur, next    State
	at           uint64
	sp           int
	notes, since int
	// states is the number of states in the trace.
	states int
}

func (w *Worker) moment() moment {
	m := moment{cur: w.cur, at: w.at, sp: w.sp, notes: len(w.notes), since: w.since}
	if w.trace != nil {
		m.states = len(w.trace.States)
	}
	m.next = w.push(len(w.next))
	copy(m.next, w.next)
	return m
}

// back takes back all that happened since the moment.
func (w *Worker) back(m *moment) {
	w.cur, w.at, w.notes, w.since = m.cur, m.at, w.notes[:m.notes], m.since
	copy(w.next, m.next)
	if w.trace != nil {
		w.trace.States, w.trace.Steps = w.trace.States[:m.states], w.trace.Steps[:m.states]
	}
}

// choice returns a choice from a set. The caller counts w.choosing down when it is done with it.
func (w *Worker) choice(of value.Set) *value.Choice {
	if w.choosing == len(w.choices) {
		w.choices = append(w.choices, value.NewChoice(of, w.random.Next))
	}
	c := w.choices[w.choosing]
	c.Reset(of)
	w.choosing++
	return c
}

// runner compiles the action of a function for a run.
func (c *compiler) runner(fn *function) {
	if fn.run == nil {
		fn.run = c.try(fn, fn.Action)
	}
}

func (c *compiler) try(fn *function, a core.Action) try {
	switch a := a.(type) {
	case *core.Guard:
		cond := c.value(fn, a.Cond).run
		return func(w *Worker, f frame) bool { return truth(cond(w, f)) }
	case *core.Assign:
		i, is := a.Var.Index, c.value(fn, a.Is).run
		return func(w *Worker, f frame) bool {
			if w.next[i] != nil {
				w.failAt(a.Pos, "QNT502", "Variable %s is assigned twice in one step", w.m.Vars[i])
			}
			w.next[i] = is(w, f)
			return true
		}
	case *core.All:
		parts := c.tries(fn, a.Parts)
		return func(w *Worker, f frame) bool {
			m := w.moment()
			for _, p := range parts {
				if !p(w, f) {
					w.back(&m)
					w.sp = m.sp
					return false
				}
			}
			w.sp = m.sp
			return true
		}
	case *core.Any:
		parts := c.tries(fn, a.Parts)
		return func(w *Worker, f frame) bool { return w.any(parts, f) }
	case *core.IfAction:
		cond, then, other := c.value(fn, a.Cond).run, c.try(fn, a.Then), c.try(fn, a.Else)
		return func(w *Worker, f frame) bool {
			if truth(cond(w, f)) {
				return then(w, f)
			}
			return other(w, f)
		}
	case *core.MatchAction:
		of := c.value(fn, a.Of).run
		var cs cases[try]
		for _, x := range a.Cases {
			slot := fn.local(x.Local).slot
			cs = append(cs, match[try]{x.Tag, slot, c.try(fn, x.Body)})
		}
		return func(w *Worker, f frame) bool { return cs.choose(of(w, f), f)(w, f) }
	case *core.LetAction:
		set, _ := c.let(fn, a.Local, a.Is, a.When, true)
		in := c.try(fn, a.In)
		return func(w *Worker, f frame) bool {
			set(w, f)
			return in(w, f)
		}
	case *core.Pick:
		return c.pick(fn, a)
	case *core.Do:
		var does info
		args := c.values(fn, a.Args, &does)
		d := c.function(a.Func)
		c.runner(d)
		enter := func(w *Worker, f, g frame) {
			for i, a := range args {
				g[d.params[i]] = a(w, f)
			}
		}
		if c.m.Explain {
			enter = entered(d, a, args)
		}
		return c.noted(noteEnd, func(w *Worker, f frame) bool {
			sp := w.sp
			g := w.push(d.slots)
			enter(w, f, g)
			ok := d.run(w, g)
			w.sp = sp
			return ok
		})
	case *core.UsedArgument:
		in := c.try(fn, a.In)
		if !c.m.Explain {
			return in
		}
		return c.noted(noteArgumentEnd, func(w *Worker, f frame) bool {
			w.notes = append(w.notes, note{kind: noteArgument, of: a.Of})
			return in(w, f)
		})
	case *core.NamedAction:
		in := c.try(fn, a.In)
		if !c.m.Explain {
			return in
		}
		args := c.arguments(fn, &a.Written)
		return c.noted(noteEnd, func(w *Worker, f frame) bool {
			w.notes = append(w.notes, note{kind: noteAction, name: a.Name, pos: a.Pos, declared: a.Declared, gets: a.Gets})
			args(w, f)
			return in(w, f)
		})
	}
	if !c.m.Tests {
		c.fail(positionOf(a), "%s is not supported here: %s", nameOf(a), onlyTests)
		return func(*Worker, frame) bool { return false }
	}
	return c.test(fn, a)
}

func (c *compiler) tries(fn *function, as []core.Action) []try {
	out := make([]try, len(as))
	for i, a := range as {
		out[i] = c.try(fn, a)
	}
	return out
}

// noted ends the note of a call, or forgets it if the action was not possible.
func (c *compiler) noted(end noteKind, call try) try {
	if !c.m.Explain {
		return call
	}
	return func(w *Worker, f frame) bool {
		before := len(w.notes)
		ok := call(w, f)
		if ok {
			w.notes = append(w.notes, note{kind: end})
		} else {
			w.notes = w.notes[:min(before, len(w.notes))]
			w.since = min(w.since, before)
		}
		return ok
	}
}

func (w *Worker) any(parts []try, f frame) bool {
	var few [16]int
	rest := few[:0]
	for i := range parts {
		rest = append(rest, i)
	}
	m := w.moment()
	defer func() { w.sp = m.sp }()
	for len(rest) > 0 {
		i := 0
		if len(rest) > 1 {
			i = int(w.random.Next() % uint64(len(rest)))
		}
		if w.m.Explain {
			w.notes = append(w.notes, note{kind: noteTry})
		}
		if parts[rest[i]](w, f) {
			return true
		}
		w.back(&m)
		rest[i] = rest[len(rest)-1]
		rest = rest[:len(rest)-1]
	}
	return false
}

func (c *compiler) pick(fn *function, a *core.Pick) try {
	set, s := c.value(fn, a.Of).run, fn.local(a.Local).slot
	body := c.try(fn, a.In)
	return func(w *Worker, f frame) bool {
		of := set(w, f).(value.Set)
		if value.IsEmpty(of) {
			return false
		}
		m := w.moment()
		choice := w.choice(of)
		ok := false
		for !ok {
			v, more := choice.Next()
			if !more {
				break
			}
			w.poll()
			f[s] = v
			if w.m.Explain {
				w.notes = append(w.notes, note{kind: notePick, name: a.Local.Name, pos: a.Pos, v: v})
			}
			if ok = body(w, f); !ok {
				w.back(&m)
			}
		}
		w.sp = m.sp
		w.choosing--
		return ok
	}
}

// test compiles an action that goes through several states.
func (c *compiler) test(fn *function, a core.Action) try {
	switch a := a.(type) {
	case *core.Then:
		first, second := c.try(fn, a.First), c.try(fn, a.Second)
		return func(w *Worker, f frame) bool {
			if !first(w, f) {
				w.failAt(a.Pos, "QNT513", "Cannot continue in then, since this is false")
			}
			w.shift()
			return second(w, f)
		}
	case *core.Reps:
		times, s := c.value(fn, a.Times).run, fn.local(a.Local).slot
		body := c.try(fn, a.Body)
		return func(w *Worker, f frame) bool {
			n := times(w, f)
			for i := value.Value(value.Int(0)); value.CompareInt(i, n) < 0; i = value.Add(i, value.Int(1)) {
				w.poll()
				if i != value.Value(value.Int(0)) {
					w.shift()
				}
				f[s] = i
				if !body(w, f) {
					w.failAt(a.Pos, "QNT513", "Cannot continue in reps, since number %v is false", i)
				}
			}
			return true
		}
	case *core.Expect:
		first, cond := c.try(fn, a.First), c.value(fn, a.Cond).run
		return func(w *Worker, f frame) bool {
			if !first(w, f) {
				w.failAt(a.Pos, "QNT508", "Cannot continue in expect, since this is false")
			}
			m := w.moment()
			w.shift()
			if !truth(cond(w, f)) {
				w.failAt(a.CondPos, "QNT508", "The condition of expect is false")
			}
			// The next action starts from here, so then goes on to the same state. It comes to the trace again.
			cur, at := w.cur, w.at
			w.back(&m)
			w.cur, w.at, w.sp = cur, at, m.sp
			return true
		}
	case *core.Fail:
		in := c.try(fn, a.Action)
		return func(w *Worker, f frame) bool { return !in(w, f) }
	}
	c.fail(syntax.Pos{}, "unknown action")
	return nil
}
