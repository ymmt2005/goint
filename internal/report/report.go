// Package report writes values and traces for people to read.
package report

import (
	"errors"
	"fmt"
	"io"
	"maps"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// width is the length of a line that a value is broken at.
const width = 100

// Names has a short form for the names of a program: without the modules, unless it would then mean another
// definition, too.
type Names map[string]string

// NewNames returns the short names of a program.
func NewNames(p *core.Program) Names {
	all := slices.Clone(p.Names)
	for _, v := range p.Vars {
		all = append(all, v.Name)
	}
	// uses counts the names that end with each short form.
	uses := map[string]int{}
	forms := func(name string) []string {
		out := []string{name}
		for {
			_, rest, ok := strings.Cut(name, "::")
			if !ok {
				return out
			}
			out = append(out, rest)
			name = rest
		}
	}
	for _, n := range all {
		for _, f := range forms(n) {
			uses[f]++
		}
	}
	short := Names{}
	for _, n := range all {
		short[n] = n
		for _, f := range forms(n) {
			if uses[f] == 1 {
				short[n] = f
			}
		}
	}
	return short
}

// Of returns the short form of a name. A name inside a definition is not among those of the program, and stays as it is.
func (n Names) Of(name string) string {
	if s, ok := n[name]; ok {
		return s
	}
	return name
}

// Event writes an event.
func (n Names) Event(e exec.Event) string {
	if e.Picked == nil {
		e.Name = n.Of(e.Name)
	}
	return e.String()
}

// Events writes what a step did.
func (n Names) Events(w io.Writer, es []exec.Event) {
	for _, e := range es {
		fmt.Fprintf(w, "  %s> %s\n", strings.Repeat("  ", e.Depth), n.Event(e))
	}
}

// messages has those of q::debug, by the number of their state.
type messages map[int][]exec.Message

func messagesOf(t *check.Trace) messages {
	out := messages{}
	for _, m := range t.Messages {
		out[m.State] = append(out[m.State], m)
	}
	return out
}

func (ms messages) write(w io.Writer, state int) {
	for _, m := range ms[state] {
		fmt.Fprintf(w, "  debug: %s %s\n", m.Text, pretty(m.Value, 2, utf8.RuneCountInString(m.Text)+10))
	}
}

// rest writes the messages that belong to no state of the trace. A step was not possible, or a test went back since a later one was not.
func (ms messages) rest(w io.Writer, states int) {
	later := slices.DeleteFunc(slices.Sorted(maps.Keys(ms)), func(state int) bool { return state < states })
	for _, state := range later {
		switch {
		case state > states:
			fmt.Fprintf(w, "On the way to state %d, which was not possible in the end\n", state)
		case state == 0:
			fmt.Fprintln(w, "Before the first state")
		default:
			fmt.Fprintln(w, "After the last state")
		}
		ms.write(w, state)
	}
}

// Messages writes only the messages of q::debug in a trace, each with the number of its state.
func Messages(w io.Writer, t *check.Trace) {
	ms := messagesOf(t)
	for i := range t.States {
		if ms[i] != nil {
			fmt.Fprintf(w, "State %d\n", i)
			ms.write(w, i)
		}
	}
	ms.rest(w, len(t.States))
}

// Trace writes the first state, and what each step did and changed. If there was more than one step, the last state
// follows in full. If the trace goes on forever, the end says how.
func Trace(w io.Writer, names Names, t *check.Trace) {
	var vars []string
	for _, v := range t.Vars {
		vars = append(vars, names.Of(v))
	}
	ms := messagesOf(t)
	for i, s := range t.States {
		fmt.Fprintf(w, "State %d\n", i)
		names.Events(w, t.Steps[i])
		ms.write(w, i)
		if i == 0 {
			state(w, vars, s)
			continue
		}
		changed(w, vars, t.States[i-1], s)
		fmt.Fprintln(w)
	}
	if n := len(t.States) - 1; n > 1 {
		fmt.Fprintf(w, "State %d in full\n", n)
		state(w, vars, t.States[n])
	}
	if l := t.Loop; l != nil {
		last := len(t.States) - 1
		if l.Back == last {
			fmt.Fprintf(w, "Then it stays in state %d forever\n\n", last)
		} else {
			fmt.Fprintf(w, "Then it goes back to state %d, and so on forever\n", l.Back)
			names.Events(w, l.Step)
			changed(w, vars, t.States[last], t.States[l.Back])
			fmt.Fprintln(w)
		}
	}
	ms.rest(w, len(t.States))
	if n := len(t.Messages); n > 0 && t.Messages[n-1].State >= len(t.States) {
		fmt.Fprintln(w)
	}
}

// changed writes how a state differs from the one before it.
func changed(w io.Writer, vars []string, before, s []value.Value) {
	for j, v := range s {
		// A test does not set all variables, and goint run allows that, too.
		if v == nil {
			continue
		}
		if before[j] == nil {
			fmt.Fprintf(w, "  %s = %s\n", vars[j], pretty(v, 2, len(vars[j])+5))
			continue
		}
		for _, c := range changes(vars[j], before[j], v) {
			fmt.Fprintf(w, "  %s\n", c)
		}
	}
}

// Same reports whether two traces have the same states, and go on in the same way.
func Same(a, b *check.Trace) bool {
	if (a.Loop == nil) != (b.Loop == nil) || a.Loop != nil && a.Loop.Back != b.Loop.Back {
		return false
	}
	return slices.EqualFunc(a.States, b.States, func(x, y []value.Value) bool { return slices.EqualFunc(x, y, value.Equal) })
}

func state(w io.Writer, vars []string, s []value.Value) {
	for i, v := range s {
		if v == nil {
			continue
		}
		fmt.Fprintf(w, "  %s = %s\n", vars[i], pretty(v, 2, len(vars[i])+5))
	}
	fmt.Fprintln(w)
}

// pretty returns a value as Quint writes it, on several lines if it is too long. The lines after the first one are
// indented, and column is where the first one starts.
func pretty(v value.Value, indent, column int) string {
	short := v.String()
	if column+utf8.RuneCountInString(short) <= width {
		return short
	}
	var open, closing string
	var items []string
	in := indent + 2
	switch v := v.(type) {
	case *value.FiniteSet:
		open, closing = "Set(", ")"
		for _, e := range v.Elems() {
			items = append(items, pretty(e, in, in))
		}
	case *value.List:
		open, closing = "[", "]"
		for _, e := range v.Elems() {
			items = append(items, pretty(e, in, in))
		}
	case *value.Tuple:
		open, closing = "(", ")"
		for _, e := range v.Elems() {
			items = append(items, pretty(e, in, in))
		}
	case *value.Map:
		open, closing = "Map(", ")"
		for _, k := range v.Keys().Elems() {
			key := pretty(k, in, in) + " -> "
			items = append(items, key+pretty(v.Get(k), in, in+utf8.RuneCountInString(key)))
		}
	case *value.Record:
		open, closing = "{", "}"
		for _, n := range v.Shape().Names() {
			items = append(items, n+": "+pretty(v.Field(n), in, in+len(n)+2))
		}
	case *value.Variant:
		return v.Tag() + "(" + pretty(v.Value(), indent, column+len(v.Tag())+1) + ")"
	default:
		return short
	}
	var b strings.Builder
	b.WriteString(open + "\n")
	for _, i := range items {
		b.WriteString(strings.Repeat(" ", in) + i + ",\n")
	}
	b.WriteString(strings.Repeat(" ", indent) + closing)
	return b.String()
}

// change is a part of a state that is different after a step.
type change struct {
	// path leads to the part, in the way that Quint would write it.
	path string
	// old is nil for a part that is new, and new is nil for one that is gone.
	old, new value.Value
}

func (c change) String() string {
	switch {
	case c.old == nil:
		return fmt.Sprintf("%s: added %s", c.path, pretty(c.new, 2, len(c.path)+10))
	case c.new == nil:
		return fmt.Sprintf("%s: removed %s", c.path, pretty(c.old, 2, len(c.path)+12))
	}
	line := fmt.Sprintf("%s: %v -> %v", c.path, c.old, c.new)
	if utf8.RuneCountInString(line)+2 <= width {
		return line
	}
	return fmt.Sprintf("%s:\n    %s\n    -> %s", c.path, pretty(c.old, 4, 4), pretty(c.new, 4, 7))
}

// changes compares two values, and returns the smallest parts that differ.
func changes(path string, a, b value.Value) []change {
	if value.Equal(a, b) {
		return nil
	}
	var out []change
	switch a := a.(type) {
	case *value.Map:
		b, ok := b.(*value.Map)
		if !ok {
			break
		}
		for _, k := range value.Union(a.Keys(), b.Keys()).Elems() {
			at := fmt.Sprintf("%s.get(%v)", path, k)
			x, before := a.Lookup(k)
			y, after := b.Lookup(k)
			switch {
			case before && after:
				out = append(out, changes(at, x, y)...)
			case before:
				out = append(out, change{at, x, nil})
			default:
				out = append(out, change{at, nil, y})
			}
		}
		return out
	case *value.Record:
		b, ok := b.(*value.Record)
		if !ok || !slices.Equal(a.Shape().Names(), b.Shape().Names()) {
			break
		}
		for _, n := range a.Shape().Names() {
			out = append(out, changes(path+"."+n, a.Field(n), b.Field(n))...)
		}
		return out
	case *value.Variant:
		b, ok := b.(*value.Variant)
		if !ok || a.Tag() != b.Tag() {
			break
		}
		if _, ok := a.Value().(*value.Record); ok {
			return changes(path+"."+a.Tag(), a.Value(), b.Value())
		}
	case *value.Tuple:
		b, ok := b.(*value.Tuple)
		if !ok || len(a.Elems()) != len(b.Elems()) {
			break
		}
		for i, x := range a.Elems() {
			out = append(out, changes(fmt.Sprintf("%s._%d", path, i+1), x, b.At(i))...)
		}
		return out
	case *value.List:
		b, ok := b.(*value.List)
		if !ok || len(a.Elems()) > len(b.Elems()) {
			break
		}
		for i, y := range b.Elems() {
			at := fmt.Sprintf("%s[%d]", path, i)
			if i < len(a.Elems()) {
				out = append(out, changes(at, a.Elems()[i], y)...)
			} else {
				out = append(out, change{at, nil, y})
			}
		}
		return out
	case *value.FiniteSet:
		b, ok := b.(*value.FiniteSet)
		if !ok || len(a.Elems()) > 0 && len(b.Elems()) > 0 && len(value.Intersect(a, b).Elems()) == 0 {
			break
		}
		for _, x := range value.Exclude(a, b).Elems() {
			out = append(out, change{path, x, nil})
		}
		for _, y := range value.Exclude(b, a).Elems() {
			out = append(out, change{path, nil, y})
		}
		return out
	}
	return []change{{path, a, b}}
}

// Count returns a number with a noun.
func Count(n int, noun string) string {
	if n != 1 {
		noun += "s"
	}
	return fmt.Sprintf("%d %s", n, noun)
}

// Mistake writes a mistake that shows only in a certain state. property returns the text of a condition. It leaves out the trace if it is among those that are
// printed already.
func Mistake(w io.Writer, names Names, e *check.SpecError, property func(condition int) string, printed ...*check.Trace) {
	in, what := "the step", "the next step"
	switch {
	case e.Property != 0:
		in = "the property " + property(e.Property)
	case len(e.Trace.States) == 0:
		in = "the initial action"
	}
	if !slices.ContainsFunc(printed, func(t *check.Trace) bool { return Same(t, e.Trace) }) {
		Trace(w, names, e.Trace)
	}
	if len(e.Trace.States) == 0 {
		what = "the initial action"
	}
	Failure(w, names, e.Err, what)
	if e.Property != 0 && len(e.Trace.States) == 0 {
		// It has nothing to do with a state.
		fmt.Fprintf(w, "    in %s\n\n", in)
		return
	}
	fmt.Fprintf(w, "    in %s, after %s\n\n", in, Count(max(0, len(e.Trace.States)-1), "step"))
}

// Failure writes a mistake, what happened before it in the same step, and the calls around it. what is the name of the step.
func Failure(w io.Writer, names Names, err error, what string) {
	m := (*exec.Mistake)(nil)
	if errors.As(err, &m) && len(m.Done) > 0 {
		fmt.Fprintf(w, "What %s did before the mistake\n", what)
		names.Events(w, m.Done)
		fmt.Fprintln(w)
	}
	fmt.Fprintf(w, "[failure] %v\n", err)
	if m != nil {
		for _, c := range slices.Backward(m.Calls) {
			fmt.Fprintf(w, "    in %s\n", names.Event(c))
		}
	}
}
