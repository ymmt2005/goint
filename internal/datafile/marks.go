package datafile

import (
	"cmp"
	"fmt"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/syntax"
)

// marks says what a step of a spec has for its tests.
type marks struct {
	// refuses is true if a condition can refuse a call, and answers if an action has an answer.
	refuses, answers bool
	// others are the places of the conditions without a reason to refuse.
	others []syntax.Pos
}

// marksOf looks at all actions that a step can take.
func marksOf(p *core.Program) *marks {
	m := &marks{refuses: len(p.Refusals) > 0}
	seen := map[*core.Func]bool{}
	var walk func(a core.Action)
	walk = func(a core.Action) {
		switch a := a.(type) {
		case *core.Guard:
			if a.Refuses == "" {
				m.others = append(m.others, a.Pos)
			}
		case *core.Answer:
			m.answers = true
			walk(a.In)
		case *core.All:
			for _, p := range a.Parts {
				walk(p)
			}
		case *core.Any:
			for _, p := range a.Parts {
				walk(p)
			}
		case *core.IfAction:
			walk(a.Then)
			walk(a.Else)
		case *core.MatchAction:
			for _, c := range a.Cases {
				walk(c.Body)
			}
		case *core.LetAction:
			walk(a.In)
		case *core.Pick:
			walk(a.In)
		case *core.NamedAction:
			walk(a.In)
		case *core.UsedArgument:
			walk(a.In)
		case *core.Do:
			if !seen[a.Func] {
				seen[a.Func] = true
				walk(a.Func.Action)
			}
		}
	}
	walk(p.Conditions[1].Action)
	return m
}

// notes names the conditions without a reason to refuse, and those that have one and never refuse a call, whose places are idle. Otherwise, somebody could think that the histories have these refusals.
func (m *marks) notes(idle []syntax.Pos) (notes []string) {
	if len(idle) > 0 {
		notes = append(notes, "goint found no call that the code must refuse because of these //goint:refuses: "+lines(idle))
	}
	if m.refuses && len(m.others) > 0 {
		notes = append(notes, "no history has a call that only one of these conditions forbids, since they have no //goint:refuses: "+lines(m.others))
	}
	return notes
}

// lines returns the files and lines of some places.
func lines(at []syntax.Pos) string {
	type line struct {
		path string
		line int
	}
	var lines []line
	for _, p := range at {
		n, _ := p.Line()
		lines = append(lines, line{p.File.Path, n})
	}
	slices.SortFunc(lines, func(a, b line) int { return cmp.Or(strings.Compare(a.path, b.path), cmp.Compare(a.line, b.line)) })
	lines = slices.Compact(lines)
	var b strings.Builder
	for i, l := range lines {
		switch {
		case i == 0:
			fmt.Fprintf(&b, "%s:%d", l.path, l.line)
		case l.path != lines[i-1].path:
			fmt.Fprintf(&b, ", and %s:%d", l.path, l.line)
		default:
			fmt.Fprintf(&b, ", %d", l.line)
		}
	}
	return b.String()
}
