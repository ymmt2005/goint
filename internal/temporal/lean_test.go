package temporal_test

import (
	"bytes"
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
	"github.com/ymmt2005/goint/internal/temporal/search"
)

// words writes a case for proofs/Main.lean, which has the format.
type words struct{ strings.Builder }

func (w *words) add(all ...any) {
	for _, a := range all {
		if w.Len() > 0 {
			w.WriteByte(' ')
		}
		fmt.Fprint(w, a)
	}
}

func (w *words) numbers(all []uint32) {
	w.add(len(all))
	for _, n := range all {
		w.add(n)
	}
}

func (w *words) set(s temporal.Set) {
	var all []uint32
	for i := range 64 * len(s) {
		if s.Has(i) {
			all = append(all, uint32(i))
		}
	}
	w.numbers(all)
}

func (w *words) graph(g *temporal.Graph) {
	w.numbers(g.Initial)
	w.numbers(g.Stay)
	w.add(g.Len())
	for s := range uint32(g.Len()) {
		to, kinds := g.Steps(s)
		w.add(len(to))
		for i := range to {
			w.add(to[i], kinds[i])
		}
	}
	w.add(len(g.True))
	for _, set := range g.True {
		w.set(set)
	}
}

func (w *words) formula(f *temporal.Formula) {
	switch f.Op {
	case temporal.OpCond:
		w.add("c", f.Cond)
		return
	case temporal.OpNot:
		w.add("not")
	case temporal.OpAnd:
		w.add("and", len(f.Args))
	case temporal.OpOr:
		w.add("or", len(f.Args))
	case temporal.OpAlways:
		w.add("always")
	case temporal.OpEventually:
		w.add("eventually")
	}
	for _, a := range f.Args {
		w.formula(a)
	}
}

func (w *words) formulas(all []*temporal.Formula) {
	w.add(len(all))
	for _, f := range all {
		w.formula(f)
	}
}

// step writes a step. marks is how many the goal has, if it is about nodes.
func (w *words) step(s temporal.Step, marks int) {
	on := func(rule string) {
		if s.On == nil {
			w.add("bad")
			return
		}
		w.add(rule)
		w.formula(s.On)
	}
	switch s.Rule {
	case temporal.Never:
		w.add("never")
	case temporal.Either:
		on("either")
	case temporal.Steady:
		on("steady")
	case temporal.Settle:
		w.add("settle")
	case temporal.Paths:
		if s.Nodes == nil {
			w.add("bad")
			return
		}
		w.add("paths")
		w.formulas(s.Nodes.Parts)
		w.formulas(s.Nodes.Fixed)
		w.formulas(s.Nodes.Often)
		w.numbers(s.Number)
	case temporal.Avoid:
		if len(s.Marks) != len(temporal.NewSet(max(1, marks))) {
			// Lean has a list of marks, and no words.
			w.add("bad")
			return
		}
		w.add("avoid")
		w.set(s.Marks)
		w.numbers(s.Number)
	case temporal.Choose:
		on("choose")
	default:
		w.add("bad")
	}
}

// comparison has the cases for the checker in Lean, and what the one of goint says to each of them.
type comparison struct {
	cases, want []string
	count       map[string]int
}

// twice reports whether a formula is in a list more than once.
func twice(all []*temporal.Formula) bool {
	seen := map[string]bool{}
	return slices.ContainsFunc(all, func(f *temporal.Formula) bool {
		had := seen[f.String()]
		seen[f.String()] = true
		return had
	})
}

// add gives the steps of next to the checker of goint until there is none. A wrong step changes nothing.
func (c *comparison) add(g *temporal.Graph, f *temporal.Formula, next func(o temporal.Open) *temporal.Step) {
	checker := temporal.NewChecker(g, f, never)
	names := []string{"never", "either", "steady", "settle", "paths", "avoid", "choose", "no rule"}
	var all, texts words
	n := 0
	merge, err := temporal.MergeConditions(g, 64*len(g.True[0]), never)
	if err != nil {
		panic(err)
	}
	merged := merge(f).String()
	if merged != f.String() {
		c.count["merged"]++
	}
	says := []string{"property " + merged}
	for o := checker.Open(); ; o = checker.Open() {
		s := next(o)
		if s == nil {
			break
		}
		if s.Nodes != nil && twice(s.Nodes.Often) {
			// Then a mark has two numbers. The checker of goint takes them for two marks, and Lean does not. No proof of the search has this.
			continue
		}
		n++
		marks := 0
		if o.Len() > 0 {
			marks = o.Last().Marks
		}
		texts.step(*s, marks)
		if err := checker.Step(*s); err != nil {
			says = append(says, "wrong")
			c.count["wrong "+names[s.Rule]]++
			continue
		}
		says = append(says, "left "+checker.Open().Text(o.Len()-1))
		c.count[names[s.Rule]]++
	}
	last := "not complete"
	if checker.Done() == nil {
		last = "accepted"
	}
	c.count[last]++
	all.graph(g)
	all.formula(f)
	all.add(n)
	if n > 0 {
		all.add(texts.String())
	}
	c.cases, c.want = append(c.cases, all.String()), append(c.want, strings.Join(append(says, last), " # "))
}

// proof returns the steps of a proof, one after the other.
func proof(steps []temporal.Step) func(temporal.Open) *temporal.Step {
	return func(temporal.Open) (s *temporal.Step) {
		if len(steps) > 0 {
			s, steps = &steps[0], steps[1:]
		}
		return s
	}
}

// isSteady reports whether a formula is always(eventually(a)) or eventually(always(a)).
func isSteady(f *temporal.Formula) bool {
	return f.Op == temporal.OpAlways && f.Args[0].Op == temporal.OpEventually || f.Op == temporal.OpEventually && f.Args[0].Op == temporal.OpAlways
}

// guess returns some steps that fit to what is left to show. Many are right, although nobody has looked for a proof.
func guess(r *rand.Rand, g *temporal.Graph, steps int) func(temporal.Open) *temporal.Step {
	return func(o temporal.Open) *temporal.Step {
		if steps--; steps < 0 || o.Len() == 0 {
			return nil
		}
		numbers := func(n int, low uint32) (all []uint32) {
			highest := uint32(1 + r.IntN(3))
			for range n {
				all = append(all, low+uint32(r.IntN(int(highest-low)+1)))
			}
			return all
		}
		goal := o.Last()
		if goal.Nodes > 0 {
			if len(goal.Or) > 0 && r.IntN(2) == 0 {
				return &temporal.Step{Rule: temporal.Choose, On: goal.Or[r.IntN(len(goal.Or))]}
			}
			marks := temporal.NewSet(max(1, goal.Marks))
			for range 1 + r.IntN(2) {
				marks.Add(r.IntN(goal.Marks + 1))
			}
			return &temporal.Step{Rule: temporal.Avoid, Marks: marks, Number: numbers(goal.Nodes, 1)}
		}
		all := parts(goal.Problem)
		if len(all) == 0 || r.IntN(6) == 0 {
			return &temporal.Step{Rule: temporal.Never}
		}
		on := all[r.IntN(len(all))]
		switch r.IntN(6) {
		case 0:
			return &temporal.Step{Rule: temporal.Settle}
		case 1:
			return &temporal.Step{Rule: temporal.Steady, On: on}
		case 2, 3:
			return &temporal.Step{Rule: temporal.Either, On: on}
		}
		n := &temporal.Nodes{}
		for _, f := range all {
			if f.Op != temporal.OpAlways && f.Op != temporal.OpEventually {
				continue
			}
			demanded := slices.ContainsFunc(goal.Problem, func(w temporal.Want) bool {
				return w.Formula.String() == f.String() && w.Value == (f.Op == temporal.OpAlways)
			})
			switch {
			case r.IntN(20) == 0:
			case isSteady(f) && r.IntN(4) > 0:
				n.Often = append(n.Often, f)
			case demanded && r.IntN(4) > 0:
				n.Fixed = append(n.Fixed, f)
			case len(n.Parts) < 3:
				n.Parts = append(n.Parts, f)
			}
		}
		return &temporal.Step{Rule: temporal.Paths, Nodes: n, Number: numbers(g.Len()<<len(n.Parts), uint32(min(1, r.IntN(4))))}
	}
}

// pairs returns a graph with many pairs of states, from each of which steps lead to the one before, and a step that gives each pair a number of its own. So the checker needs more than one of its blocks, for the states and for the sets of marks.
func pairs(r *rand.Rand) (*temporal.Graph, func(temporal.Open) *temporal.Step) {
	const states = 2200
	g := &temporal.Graph{Initial: []uint32{states - 1}, True: judge.Kinds(judge.Conditions)}
	for i := range uint32(states) {
		// Condition 0 is about the state.
		kind := func() uint32 { return uint32(r.IntN(1<<(judge.Conditions-1)))<<1 | i&1 }
		steps := []uint32{i ^ 1, kind()}
		if i > 1 {
			steps = append(steps, i-2, kind())
		}
		judge.Add(g, kind(), steps...)
	}
	done := false
	return g, func(o temporal.Open) *temporal.Step {
		if done || o.Len() == 0 {
			return nil
		}
		done = true
		n := &temporal.Nodes{}
		for _, f := range parts(o.Last().Problem) {
			if isSteady(f) {
				n.Often = append(n.Often, f)
			}
		}
		var number []uint32
		for i := range uint32(states) {
			number = append(number, 1+i/2)
		}
		return &temporal.Step{Rule: temporal.Paths, Nodes: n, Number: number}
	}
}

// avoidTwice returns a proof with goals that come from the same "avoid". A mark that one of them avoids can still be in the others, so the proof is not complete.
func avoidTwice() (*temporal.Graph, *temporal.Formula, func(temporal.Open) *temporal.Step) {
	g := &temporal.Graph{Initial: []uint32{0, 1}, True: judge.Kinds(4)}
	judge.Add(g, 0, 2, 0b1010)
	judge.Add(g, 0b1110)
	judge.Add(g, 0, 0, 0)
	var often []*temporal.Formula
	for i := range 4 {
		often = append(often, temporal.Infinitely(temporal.Cond(i)))
	}
	f := temporal.Not(temporal.And(temporal.Not(often[0]), temporal.Or(temporal.Not(often[1]), often[2]), often[3]))
	return g, f, proof([]temporal.Step{
		{Rule: temporal.Paths, Nodes: &temporal.Nodes{Often: often}, Number: []uint32{1, 1, 1}},
		{Rule: temporal.Avoid, Marks: temporal.Set{1 << 0}, Number: []uint32{1, 2, 1}},
		{Rule: temporal.Avoid, Marks: temporal.Set{1 << 1}, Number: []uint32{1, 1}},
		{Rule: temporal.Avoid, Marks: temporal.Set{1 << 0}, Number: []uint32{1}},
	})
}

// find returns the proof of the search, if there is one.
func find(g *temporal.Graph, f *temporal.Formula) (steps []temporal.Step) {
	loop, err := search.FirstWay(g, f, never, func(s temporal.Step) error {
		s.Number, s.Marks = slices.Clone(s.Number), slices.Clone(s.Marks)
		steps = append(steps, s)
		return nil
	})
	if loop != nil || err != nil {
		return nil
	}
	return steps
}

// TestLean compares the checker, and MergeConditions, with those in proofs/, which Lean has proved to be right. Both must say the same after each step of a proof, whether the property is true or not. The proofs/README.md says how to run it.
func TestLean(t *testing.T) {
	program := os.Getenv("GOINT_LEAN")
	if program == "" {
		t.Skip("GOINT_LEAN does not have the path of the checker in Lean")
	}
	const tries = 20000
	for part := range uint64(4) {
		t.Run(fmt.Sprint(part), func(t *testing.T) {
			t.Parallel()
			r := rand.New(rand.NewPCG(20, part))
			c := &comparison{count: map[string]int{}}
			for i := range tries {
				s, f := judge.Small(r)
				g := s.Graph()
				if i%4 < 2 {
					// This also makes some conditions the same.
					g = usedKinds(g)
				}
				if i%3 == 0 {
					if i%2 == 0 {
						// Such a condition can be about a step. The checker must refuse to show anything about it.
						f = temporal.Or(f, temporal.Cond(r.IntN(judge.Conditions)))
					}
					c.add(g, f, guess(r, g, 12))
					continue
				}
				if i%50 == 1 {
					g, f = judge.Wide(r, s, f, 60+r.IntN(10))
					// Here, the graph says something about more than 64 conditions.
					c.add(g, f, proof([]temporal.Step{{Rule: temporal.Settle}}))
				}
				steps := find(g, f)
				if len(steps) == 0 {
					continue
				}
				for _, s := range steps {
					if s.Nodes != nil && twice(s.Nodes.Often) {
						t.Fatalf("the search has a mark twice: %v", s.Nodes.Often)
					}
				}
				if i%3 == 1 {
					steps = judge.Damage(r, steps)
				}
				c.add(g, f, proof(steps))
			}
			c.add(avoidTwice())
			for range 3 {
				g, next := pairs(r)
				cond := func() *temporal.Formula { return temporal.Cond(r.IntN(judge.Conditions)) }
				// All that remains of this problem says what happens infinitely often.
				c.add(g, temporal.Not(temporal.And(temporal.StrongFair(cond(), cond()), temporal.WeakFair(cond(), cond()), temporal.Eventually(temporal.Always(temporal.Or(cond(), cond()))))), next)
				if last := c.want[len(c.want)-1]; !strings.Contains(last, " # left ") {
					t.Fatalf("the checker has a problem with the pairs: %s", last)
				}
			}
			for _, what := range []string{"never", "either", "steady", "settle", "paths", "avoid", "choose", "wrong never", "wrong either", "wrong steady", "wrong paths", "wrong avoid", "wrong choose", "merged", "accepted", "not complete"} {
				if c.count[what] < 20 {
					t.Errorf("only %d times %q", c.count[what], what)
				}
			}
			c.compare(t, program)
		})
	}
}

// compare runs the checker in Lean.
func (c *comparison) compare(t *testing.T, program string) {
	t.Log(c.count)
	run := exec.Command(program)
	run.Stdin = strings.NewReader(strings.Join(c.cases, "\n") + "\n")
	var problems bytes.Buffer
	run.Stderr = &problems
	out, err := run.Output()
	if err != nil {
		t.Fatalf("%v: %s", err, problems.String())
	}
	answers := strings.Split(strings.TrimSuffix(string(out), "\n"), "\n")
	if len(answers) != len(c.want) {
		t.Fatalf("%d answers for %d cases", len(answers), len(c.want))
	}
	// short leaves out the end of a long text.
	short := func(s string) string { return s[:min(len(s), 3000)] }
	wrong := 0
	for i, want := range c.want {
		if answers[i] == want {
			continue
		}
		if wrong++; wrong > 3 {
			continue
		}
		lean, goint := strings.Split(answers[i], " # "), strings.Split(want, " # ")
		// Both begin with the new property. Then they have an answer for each step, and the last word.
		n := 0
		for n < min(len(lean), len(goint))-1 && lean[n] == goint[n] {
			n++
		}
		t.Errorf("after step %d of %s\ngoint: %s\nLean:  %s", n, short(c.cases[i]), short(goint[n]), short(lean[n]))
	}
	if wrong > 0 {
		t.Errorf("%d of %d cases differ", wrong, len(c.want))
	}
}
