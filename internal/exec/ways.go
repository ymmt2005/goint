package exec

import (
	"errors"
	"slices"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/value"
)

// Way is what the ways through an action have in common that have the same name and the same choices.
type Way struct {
	// Action is that of Call, or empty.
	Action string
	// Picks are the choices on the way, in their order.
	Picks []*core.Pick
	// Guarded is false if one of the ways has no condition. An if is a condition, unless each of its branches has such a way.
	Guarded bool
}

// maxWays is how many ways through an action Ways follows at the same time.
const maxWays = 1 << 14

// ErrWays is the error for an action that has more.
var ErrWays = errors.New("the action has too many ways to list them")

// way is one while Ways follows it. The notes are those of a worker, without values.
type way struct {
	notes   []note
	picks   []*core.Pick
	guarded bool
}

// A sequenceID gives equal slices the same number within a split. Zero
// denotes the empty sequence. Each additional element extends a prefix.
type sequenceID[T comparable] map[prefix[T]]int

type prefix[T comparable] struct {
	prev int
	item T
}

func (ids sequenceID[T]) add(prev int, item T) int {
	k := prefix[T]{prev, item}
	if id := ids[k]; id != 0 {
		return id
	}
	id := len(ids) + 1
	ids[k] = id
	return id
}

func (ids sequenceID[T]) id(items []T) int {
	var id int
	for _, item := range items {
		id = ids.add(id, item)
	}
	return id
}

// noteKey includes only the fields used by naming.
type noteKey struct {
	kind     noteKind
	name     string
	declared bool
	of       *core.Argument
	gets     int
}

type wayKey struct {
	notes, picks int
}

// A role identifies ways with the same name and choices. While walking
// the action, open says whether a later call can still change the name.
type role struct {
	name  string
	picks int
	open  bool
}

func (w way) role(picks int) role {
	at, open := naming(w.notes)
	r := role{picks: picks, open: open}
	if at >= 0 {
		r.name = Declared(w.notes[at].name)
	}
	return r
}

// Ways returns what an action can do, without running it. So some of the ways may never be possible. They are in the order of the source.
func Ways(condition *core.Func) ([]Way, error) {
	ws, err := waysOf(rootOf(condition).Action, []way{{}})
	if err != nil {
		return nil, err
	}
	var out []Way
	at := map[role]int{}
	picks := sequenceID[*core.Pick]{}
	for _, w := range ws {
		key := w.role(picks.id(w.picks))
		key.open = false // There are no more calls.
		if i, ok := at[key]; ok {
			out[i].Guarded = out[i].Guarded && w.guarded
			continue
		}
		at[key] = len(out)
		out = append(out, Way{Action: key.name, Picks: w.picks, Guarded: w.guarded})
	}
	return out, nil
}

func noteAll(ws []way, n note) []way {
	out := make([]way, len(ws))
	for i, w := range ws {
		out[i] = way{append(slices.Clip(w.notes), n), w.picks, w.guarded}
	}
	return out
}

func guardAll(ws []way) []way {
	out := slices.Clone(ws)
	for i := range out {
		out[i].guarded = true
	}
	return out
}

// waysOf returns how the ways go on through an action.
func waysOf(a core.Action, ws []way) ([]way, error) {
	// split goes on in several actions. If a condition chooses one of them, a way is only without a condition if each of them has one like it.
	split := func(as []core.Action, ws []way, chosen bool) ([]way, error) {
		var out []way
		at := map[wayKey]int{}
		notes := sequenceID[noteKey]{}
		args := sequenceID[*core.Argument]{}
		picks := sequenceID[*core.Pick]{}
		// free counts the actions that have such a way.
		free := map[role]int{}
		for _, a := range as {
			more, err := waysOf(a, ws)
			if err != nil {
				return nil, err
			}
			found := map[role]bool{}
			for _, w := range more {
				k := wayKey{picks: picks.id(w.picks)}
				for _, n := range w.notes {
					k.notes = notes.add(k.notes, noteKey{n.kind, n.name, n.declared, n.of, args.id(n.gets)})
				}
				if chosen && !w.guarded {
					if r := w.role(k.picks); !found[r] {
						found[r] = true
						free[r]++
					}
				}
				if i, ok := at[k]; ok {
					out[i].guarded = out[i].guarded && w.guarded
					continue
				}
				at[k] = len(out)
				if out = append(out, w); len(out) > maxWays {
					return nil, ErrWays
				}
			}
		}
		if chosen {
			for i, w := range out {
				out[i].guarded = w.guarded || free[w.role(picks.id(w.picks))] < len(as)
			}
		}
		return out, nil
	}
	// around puts two notes around an action.
	around := func(before note, a core.Action, after noteKind) ([]way, error) {
		ws, err := waysOf(a, noteAll(ws, before))
		return noteAll(ws, note{kind: after}), err
	}
	switch a := a.(type) {
	case *core.Guard:
		if l, ok := a.Cond.(*core.Lit); ok && value.Equal(l.Is, value.Bool(true)) {
			return ws, nil
		}
		return guardAll(ws), nil
	case *core.Answer:
		return waysOf(a.In, ws)
	case *core.All:
		for _, p := range a.Parts {
			var err error
			if ws, err = waysOf(p, ws); err != nil {
				return nil, err
			}
		}
	case *core.Any:
		return split(a.Parts, noteAll(ws, note{kind: noteTry}), false)
	case *core.IfAction:
		return split([]core.Action{a.Then, a.Else}, ws, true)
	case *core.MatchAction:
		var as []core.Action
		for _, c := range a.Cases {
			as = append(as, c.Body)
		}
		return split(as, ws, true)
	case *core.LetAction:
		return waysOf(a.In, ws)
	case *core.Pick:
		out := slices.Clone(ws)
		for i, w := range ws {
			out[i].picks = append(slices.Clip(w.picks), a)
		}
		return waysOf(a.In, out)
	case *core.Do:
		name := a.Name
		if name == "" {
			name = a.Func.Name
		}
		return around(note{kind: noteAction, name: name, declared: a.Name != ""}, a.Func.Action, noteEnd)
	case *core.NamedAction:
		return around(note{kind: noteAction, name: a.Name, declared: a.Declared, gets: a.Gets}, a.In, noteEnd)
	case *core.UsedArgument:
		return around(note{kind: noteArgument, of: a.Of}, a.In, noteArgumentEnd)
	}
	return ws, nil
}
