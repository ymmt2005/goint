package modeltest

import (
	"fmt"
	"reflect"
	"slices"

	"github.com/ymmt2005/goint/spec"
)

// change is a step that changes the state, and the marks of StrongFair and WeakFair that it has.
type change struct {
	to    int
	marks []spec.Mark
}

// checkSteps returns what is wrong with a property of a step, or "".
func (x *explorer[M]) checkSteps(m reflect.Method) string {
	for from := range x.states {
		for _, c := range x.changes[from] {
			if !m.Func.Call([]reflect.Value{reflect.ValueOf(copyOf(x.states[from])), reflect.ValueOf(copyOf(x.states[c.to]))})[0].Bool() {
				return fmt.Sprintf("%s is false for the step from %+v to %+v", m.Name, reflect.ValueOf(x.states[from]).Elem(), reflect.ValueOf(x.states[c.to]).Elem())
			}
		}
	}
	return ""
}

// checkTemporal asks the method in each initial state what must happen in the end, and then looks for a run without an end in which it does not. It returns what is wrong, or "".
func (x *explorer[M]) checkTemporal(m reflect.Method) string {
	for i, first := range x.first {
		if first.call != nil {
			continue // not an initial state
		}
		// The functions in the property look at now, whatever state it has then.
		now := copyOf(x.states[i])
		property := m.Func.Call([]reflect.Value{reflect.ValueOf(now)})[0].Interface().(spec.Temporal)
		in := func(s int, f func() bool) bool {
			reflect.ValueOf(now).Elem().Set(reflect.ValueOf(x.states[s]).Elem())
			return f()
		}
		all := x.from([]int{i}, func(int) bool { return true })
		var check func(p spec.Temporal) string
		check = func(p spec.Temporal) string {
			if p.All != nil {
				for _, p := range p.All {
					if wrong := check(p); wrong != "" {
						return wrong
					}
				}
				return ""
			}
			never := make([]bool, len(x.states)) // where Then is false
			for _, s := range all {
				never[s] = !in(s, p.Then)
			}
			if p.If == nil {
				return x.noEnd(m.Name, all, func(s int) bool { return never[s] })
			}
			begin := slices.DeleteFunc(slices.Clone(all), func(s int) bool { return !in(s, p.If) || !never[s] }) // asks If in every state, since a mistake counts everywhere
			return x.noEnd(m.Name, x.from(begin, func(s int) bool { return never[s] }), func(int) bool { return true })
		}
		if wrong := check(property); wrong != "" {
			return wrong
		}
	}
	return ""
}

// from returns the states to which steps lead from some states, all in states that are allowed.
func (x *explorer[M]) from(states []int, allowed func(int) bool) []int {
	seen, out := make([]bool, len(x.states)), []int{}
	for _, s := range states {
		seen[s], out = true, append(out, s)
	}
	for i := 0; i < len(out); i++ {
		for _, c := range x.changes[out[i]] {
			if !seen[c.to] && allowed(c.to) {
				seen[c.to], out = true, append(out, c.to)
			}
		}
	}
	return out
}

// noEnd looks for a fair run that stays in these states forever and is in a bad one again and again. It returns what is wrong, or "".
func (x *explorer[M]) noEnd(name string, states []int, bad func(int) bool) string {
	for _, part := range x.parts(states) {
		if !slices.ContainsFunc(part, bad) {
			continue
		}
		inside := map[int]bool{}
		for _, s := range part {
			inside[s] = true
		}
		// In how many states a step with a mark is possible, and which marks have a step inside.
		possible, happens := map[spec.Mark]int{}, map[spec.Mark]bool{}
		for _, s := range part {
			here := map[spec.Mark]bool{}
			for _, c := range x.changes[s] {
				for _, m := range c.marks {
					here[m] = true
					if inside[c.to] {
						happens[m] = true
					}
				}
			}
			for m := range here {
				possible[m]++
			}
		}
		unfair, left := false, slices.Clone(part)
		for m, n := range possible {
			if happens[m] {
				continue
			}
			if !m.Strong {
				unfair = unfair || n == len(part)
				continue
			}
			// A fair run stays only where this is not possible.
			left = slices.DeleteFunc(left, func(s int) bool {
				return slices.ContainsFunc(x.changes[s], func(c change) bool { return slices.Contains(c.marks, m) })
			})
		}
		if unfair {
			continue
		}
		if len(left) == len(part) {
			s := part[slices.IndexFunc(part, bad)]
			return fmt.Sprintf("%s is false: a run can be in this state again and again, or stay there, among %d states: %+v", name, len(part), reflect.ValueOf(x.states[s]).Elem())
		}
		if wrong := x.noEnd(name, left, bad); wrong != "" {
			return wrong
		}
	}
	return ""
}

// parts returns the strongly connected parts of some states, by the algorithm of Tarjan. A state without a loop is a part, too, since nothing may happen any more.
func (x *explorer[M]) parts(states []int) (out [][]int) {
	const none = 0
	number, low, stack := map[int]int{}, map[int]int{}, []int{}
	allowed, open := map[int]bool{}, map[int]bool{}
	for _, s := range states {
		allowed[s] = true
	}
	type frame struct{ state, next int }
	for _, root := range states {
		if number[root] != none {
			continue
		}
		enter := func(s int) frame {
			number[s] = len(number) + 1
			low[s], open[s], stack = number[s], true, append(stack, s)
			return frame{s, 0}
		}
		frames := []frame{enter(root)}
		for len(frames) > 0 {
			f := &frames[len(frames)-1]
			if changes := x.changes[f.state]; f.next < len(changes) {
				to := changes[f.next].to
				f.next++
				switch {
				case !allowed[to]:
				case number[to] == none:
					frames = append(frames, enter(to))
				case open[to]:
					low[f.state] = min(low[f.state], number[to])
				}
				continue
			}
			s := f.state
			frames = frames[:len(frames)-1]
			if len(frames) > 0 {
				before := frames[len(frames)-1].state
				low[before] = min(low[before], low[s])
			}
			if low[s] == number[s] {
				i := slices.Index(stack, s)
				part := slices.Clone(stack[i:])
				stack = stack[:i]
				for _, p := range part {
					open[p] = false
				}
				out = append(out, part)
			}
		}
	}
	return out
}
