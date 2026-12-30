package temporal_test

import (
	"fmt"
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

func never(int) error { return nil }

// check gives a proof to the checker.
func check(g *temporal.Graph, f *temporal.Formula, proof []temporal.Step) error {
	c := temporal.NewChecker(g, f, never)
	for _, s := range proof {
		if err := c.Step(s); err != nil {
			return err
		}
	}
	return c.Done()
}

// TestWrongProofs has wrong proofs. Each property is false, and the checker must say why the proof is wrong.
func TestWrongProofs(t *testing.T) {
	c1, c2, c3 := temporal.Cond(1), temporal.Cond(2), temporal.Cond(3)
	not, and, or, implies := temporal.Not, temporal.And, temporal.Or, temporal.Implies
	always, eventually, infinitely := temporal.Always, temporal.Eventually, temporal.Infinitely
	// These are the kinds of steps, as bits.
	const none, one, two, three = 0, 1 << 1, 1 << 2, 1 << 3
	graph := func(kinds ...[]int) *judge.Steps { return &judge.Steps{Initial: []uint32{0}, Kinds: kinds} }
	paths := func(n temporal.Nodes, numbers ...uint32) temporal.Step {
		return temporal.Step{Rule: temporal.Paths, Nodes: &n, Number: numbers}
	}
	avoid := func(marks uint64, numbers ...uint32) temporal.Step {
		return temporal.Step{Rule: temporal.Avoid, Marks: temporal.Set{marks}, Number: numbers}
	}
	choose := func(on *temporal.Formula) temporal.Step { return temporal.Step{Rule: temporal.Choose, On: on} }
	still := graph([]int{one})
	// The first step has condition 1, and nothing happens after it.
	once := graph([]int{none, one}, []int{-1, none})
	// The two states follow each other, and only a step from one to the other has condition 3.
	ring := graph([]int{one, one | three}, []int{two | three, two})
	// Only the step to state 1 has condition 1, and only the one back has condition 2.
	there := graph([]int{none, one}, []int{two, none})
	// The first condition decides whether the first step is the one to state 1.
	moves := graph([]int{one, none}, []int{-1, none})
	kept := eventually(and(c2, not(always(c1))))
	fs := func(fs ...*temporal.Formula) []*temporal.Formula { return fs }
	proof := func(steps ...temporal.Step) []temporal.Step { return steps }
	// In both states, only the step to the other one has a condition.
	turns := graph([]int{none, one}, []int{two, none})
	// The behavior goes from the first state to the second one, and then on between that and the third.
	exit := graph([]int{none, one, none}, []int{-1, none, two}, []int{-1, three, none})
	both := fs(infinitely(c1), infinitely(c2))
	all := fs(infinitely(c1), infinitely(c2), infinitely(c3))
	oneOf := or(infinitely(c1), infinitely(c2))
	notBoth := not(and(infinitely(c1), infinitely(c2)))

	for _, c := range []struct {
		name  string
		s     *judge.Steps
		f     *temporal.Formula
		proof []temporal.Step
		want  string
	}{
		{"no proof", still, not(c1), nil, "the proof is not complete"},
		{"nothing is wrong", still, not(eventually(c1)), proof(temporal.Step{Rule: temporal.Never}), "the problem is not done"},
		{"no such rule", still, not(eventually(c1)), proof(temporal.Step{Rule: 9}), "there is no such rule"},
		{"no nodes", still, not(eventually(c1)), proof(temporal.Step{Rule: temporal.Paths}), "the rule has no nodes"},
		{"either without a formula", still, not(eventually(c1)), proof(temporal.Step{Rule: temporal.Either}), "the problem has no such formula"},
		{"steady without a formula", still, not(eventually(c1)), proof(temporal.Step{Rule: temporal.Steady}), "the formula is not steady"},
		{"avoid without nodes", still, not(eventually(c1)), proof(avoid(1, 1)), "the rule is not for this goal"},
		{"choose without nodes", still, not(oneOf), proof(choose(oneOf)), "the rule is not for this goal"},
		{
			"either for another formula", still, not(eventually(c1)),
			proof(temporal.Step{Rule: temporal.Either, On: or(eventually(c2), eventually(c3))}), "the problem has no such formula",
		},
		{
			"either for an and that should be true", still, not(eventually(or(c1, c2))),
			proof(temporal.Step{Rule: temporal.Either, On: eventually(c1)}), "the problem has no such formula",
		},
		{
			"either for a formula without cases", still, not(eventually(c1)),
			proof(temporal.Step{Rule: temporal.Either, On: eventually(c1)}), "the formula has no cases",
		},
		{
			// It is false that c1 and c2 happen at the same time, but both happen.
			"either below eventually, for an and", ring, implies(infinitely(c3), eventually(and(c1, c2))),
			proof(temporal.Step{Rule: temporal.Either, On: eventually(and(c1, c2))}), "the formula has no cases",
		},
		{
			"a case is missing", still, not(or(always(c2), always(c1))),
			proof(
				temporal.Step{Rule: temporal.Either, On: or(always(c2), always(c1))},
				paths(temporal.Nodes{Fixed: fs(always(c2))}, 1),
			), "the proof is not complete",
		},
		{
			"a case is shown by itself", still, not(or(always(c1), always(c2))),
			proof(temporal.Step{Rule: temporal.Either, On: or(always(c1), always(c2))}, temporal.Step{Rule: temporal.Never}), "the problem is not done",
		},
		{
			// The first case has always(c2) with both values. The second one has only eventually(c1) of the first one.
			"a case has only one formula of the one before", still, not(and(eventually(c1), not(always(c2)), or(and(eventually(c1), always(c2)), always(c1)))),
			proof(
				temporal.Step{Rule: temporal.Either, On: or(and(eventually(c1), always(c2)), always(c1))},
				temporal.Step{Rule: temporal.Never}, temporal.Step{Rule: temporal.Never},
			), "the problem is not done",
		},
		{
			// Both parts of the "or" are true. The rest of the problem demands the second one, so there is no case before what is left.
			"a part that the rest demands is shown by itself", graph([]int{one | two}), not(and(or(eventually(c1), eventually(c2)), eventually(c2), or(eventually(c1), always(c3)))),
			proof(
				temporal.Step{Rule: temporal.Either, On: or(eventually(c1), eventually(c2))},
				temporal.Step{Rule: temporal.Either, On: or(eventually(c1), always(c3))},
				temporal.Step{Rule: temporal.Never}, paths(temporal.Nodes{Parts: fs(eventually(c2)), Fixed: fs(always(c3))}, 0, 1),
			), "the problem is not done",
		},
		{
			// Condition 1 happens, and later it does not happen any more.
			"steady for a formula that is not", once, not(and(eventually(c1), eventually(not(eventually(c1))))),
			proof(temporal.Step{Rule: temporal.Steady, On: eventually(c1)}, temporal.Step{}, temporal.Step{}), "the formula is not steady",
		},
		{
			"a fixed formula that should have the other value", once, not(eventually(c1)),
			proof(paths(temporal.Nodes{Fixed: fs(eventually(c1))}, 1, 1)), "a formula can have another value at a start",
		},
		{
			"a fixed formula that is not in the problem", graph([]int{one, none}, []int{-1, one}), not(eventually(and(c1, always(c1)))),
			proof(paths(temporal.Nodes{Parts: fs(eventually(and(c1, always(c1)))), Fixed: fs(always(c1))}, 2, 2, 1, 1)), "a formula can have another value at a start",
		},
		{
			"a formula inside of a part has no bit", graph([]int{one | two, one | two}, []int{-1, none}), not(kept),
			proof(paths(temporal.Nodes{Parts: fs(kept)}, 1, 1, 1, 1)), "a formula has no bit",
		},
		{
			"a formula inside of a fixed part has no bit", there, eventually(and(c1, always(not(c2)))),
			proof(paths(temporal.Nodes{Fixed: fs(eventually(and(c1, always(not(c2)))))}, 1, 1)), "a formula has no bit",
		},
		{
			"a formula inside of fairness has no bit", graph([]int{one | two, one | two}, []int{none, none}), not(always(kept)),
			proof(paths(temporal.Nodes{Often: fs(always(kept))}, 1, 1)), "a formula has no bit",
		},
		{
			"a formula has no bit and no mark", still, not(eventually(c1)),
			proof(paths(temporal.Nodes{}, 1)), "the value of a formula is not known at a start",
		},
		{
			"an or with bits", still, not(or(eventually(c1), eventually(c2))),
			proof(paths(temporal.Nodes{Parts: fs(eventually(c1), eventually(c2))}, 1, 1, 1, 1)), "the value of a formula is not known at a start",
		},
		{
			"an or of marks, one of them without a number", still, not(oneOf),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c2))}, 1)), "the value of a formula is not known at a start",
		},
		{
			"a mark for a formula that is not steady", graph([]int{none}), not(always(not(c1))),
			proof(paths(temporal.Nodes{Often: fs(always(not(c1)))}, 1)), "the formula does not speak of what happens infinitely often",
		},
		{
			"a mark for an or", still, not(oneOf),
			proof(paths(temporal.Nodes{Often: fs(oneOf)}, 1)), "the formula does not speak of what happens infinitely often",
		},
		{
			"a part without a temporal operator", still, not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: fs(c1)}, 1, 1)), "a part has no temporal operator",
		},
		{
			"a part twice", still, not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: fs(eventually(c1), eventually(c1))}, 1, 1, 1, 1)), "a part is there twice",
		},
		{
			"a part that is also fixed", graph([]int{none}), eventually(c1),
			proof(paths(temporal.Nodes{Parts: fs(eventually(c1)), Fixed: fs(eventually(c1))}, 1, 1)), "a part is there twice",
		},
		{
			"the first step is another one", moves, c1,
			proof(paths(temporal.Nodes{}, 0, 0)), "a condition outside of all temporal operators is not about the state",
		},
		{
			"no number for the start", still, not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: fs(eventually(c1))}, 1, 0)), "a start has no number",
		},
		{
			"too few numbers", still, not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: fs(eventually(c1))}, 1)), "each node needs a number",
		},
		{
			"too many numbers", still, not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: fs(eventually(c1))}, 1, 1, 1)), "each node needs a number",
		},
		{
			"another first step after one that is the same", graph([]int{one, one, none}, []int{-1, one}, []int{-1, -1, one}), c1,
			proof(paths(temporal.Nodes{}, 0, 0, 0)), "a condition outside of all temporal operators is not about the state",
		},
		{
			"a number that is too high", still, not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: fs(eventually(c1))}, 1, 3)), "a number is too high",
		},
		{
			"too many bits", graph([]int{one}), not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: slices.Repeat(fs(eventually(c1)), 31)}, 1)), "the bits have no place",
		},
		{
			"more nodes than numbers can count", graph([]int{one, one, one, one}, []int{one, one, one, one}, []int{one, one, one, one}, []int{one, one, one, one}), not(eventually(c1)),
			proof(paths(temporal.Nodes{Parts: slices.Repeat(fs(eventually(c1)), 30)})), "there are too many nodes",
		},
		{
			"a step to a higher number", there, not(infinitely(c1)),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1, 2)), "a step leads to a higher number",
		},
		{
			"a step to a node without a number", there, not(infinitely(c1)),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1, 0)), "a step leads to a node without a number",
		},
		{
			"no reason why a loop does not count", still, not(infinitely(c1)),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1)), "the proof is not complete",
		},
		{
			"paths twice", still, not(infinitely(c1)),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1), paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1)), "the rule is not for this goal",
		},
		{
			"avoid no mark", still, not(infinitely(c1)),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1), avoid(0, 1)), "there are no such marks",
		},
		{
			"avoid a mark that is not there", still, not(infinitely(c1)),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1), avoid(1<<1, 1)), "there are no such marks",
		},
		{
			"avoid with too many words", still, not(infinitely(c1)),
			proof(paths(temporal.Nodes{Often: fs(infinitely(c1))}, 1), temporal.Step{Rule: temporal.Avoid, Marks: temporal.Set{1, 0, 0}, Number: []uint32{1}}), "there are no such marks",
		},
		{
			"avoid a mark that a behavior can have", turns, notBoth,
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1, 1, 1)), "a path can have a mark again and again, and meet the condition",
		},
		{
			// Condition 2 must not happen again and again, but condition 1 can.
			"avoid one mark too many", graph([]int{one, one}, []int{two, two}), implies(infinitely(c1), infinitely(c2)),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1|1<<0, 2, 1)), "a path can have a mark again and again, and meet the condition",
		},
		{
			"no numbers without a mark", graph([]int{one, one}, []int{two, two}), implies(infinitely(c1), infinitely(c2)),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1, 0, 0)), "each node needs a number",
		},
		{
			"too few numbers without a mark", graph([]int{one, one}, []int{two, two}), implies(infinitely(c1), infinitely(c2)),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1, 1)), "each node needs a number",
		},
		{
			"too many numbers without a mark", graph([]int{one, one}, []int{two, two}), implies(infinitely(c1), infinitely(c2)),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1, 1, 1, 1)), "each node needs a number",
		},
		{
			"a number without a mark that is too high", graph([]int{one, one}, []int{two, two}), implies(infinitely(c1), infinitely(c2)),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1, 3, 1)), "a number is too high",
		},
		{
			"a step to a higher number without a mark", graph([]int{one, one}, []int{two, two}), implies(infinitely(c1), infinitely(c2)),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1, 1, 2)), "a step leads to a higher number",
		},
		{
			// There is still the loop in the first state.
			"nothing after avoid", graph([]int{one, one}, []int{two, two}), implies(infinitely(c1), infinitely(c2)),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), avoid(1<<1, 2, 1)), "the proof is not complete",
		},
		{
			"choose something else", turns, not(oneOf),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), choose(notBoth)), "the condition has no such formula",
		},
		{
			"choose nothing", turns, not(oneOf),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), choose(nil)), "the condition has no such formula",
		},
		{
			"choose what the condition demands anyway", turns, not(and(infinitely(c1), infinitely(c2))),
			proof(paths(temporal.Nodes{Often: both}, 1, 1), choose(infinitely(c1))), "the condition has no such formula",
		},
		{
			// The first part is impossible, since condition 1 is before the loop. The second part is what happens.
			"one part of choose has no proof", exit, not(or(infinitely(c1), and(infinitely(c2), infinitely(c3)))),
			proof(paths(temporal.Nodes{Often: all}, 2, 1, 1), choose(or(infinitely(c1), and(infinitely(c2), infinitely(c3))))), "the proof is not complete",
		},
	} {
		g := c.s.Graph()
		if _, found := judge.Bad(g, c.f, 4); !found {
			t.Errorf("%s: the property is true, so this shows nothing", c.name)
		}
		if err := check(g, c.f, c.proof); err == nil || err.Error() != c.want {
			t.Errorf("%s: %v, want: %s", c.name, err, c.want)
		}
		// The same must be so if there are 64 other marks before those of the proof.
		if err := check(g, c.f, manyMarks(c.proof, infinitely(and(c1, c2, c3)))); err == nil || err.Error() != c.want {
			t.Errorf("%s, with many marks: %v, want: %s", c.name, err, c.want)
		}
	}

	right := temporal.Step{Rule: temporal.Never}
	if err := check(still.Graph(), temporal.True, []temporal.Step{right}); err != nil {
		t.Error(err)
	}
	if err := check(still.Graph(), temporal.True, []temporal.Step{right, right}); err == nil {
		t.Error("the checker accepts a step for which there is no problem")
	}
}

// manyMarks returns a proof with 64 more formulas in each Often, before those that are there. No step asks for them.
func manyMarks(proof []temporal.Step, other *temporal.Formula) (all []temporal.Step) {
	parts := 0
	for _, s := range proof {
		if s.Nodes != nil {
			n := *s.Nodes
			parts = len(n.Parts)
			n.Often = append(slices.Repeat([]*temporal.Formula{other}, 64), n.Often...)
			s.Nodes = &n
		}
		if len(s.Marks) == 1 {
			bits := s.Marks[0]
			of := uint64(1)<<parts - 1
			s.Marks = temporal.Set{bits & of, bits &^ of}
		}
		all = append(all, s)
	}
	return all
}

// prover looks for a proof of anything that the checker would accept. It knows nothing of a good way to search, and so tries all rules, bits, marks and numbers, until it has tried enough.
type prover struct {
	*temporal.Checker
	states int
	// tries is how many steps it can still try.
	tries int
	// used says which rules are in the proof.
	used map[temporal.Rule]bool
}

// parts returns the parts of some formulas, each of them once.
func parts(problem []temporal.Want) (all []*temporal.Formula) {
	seen := map[string]bool{}
	var visit func(f *temporal.Formula)
	visit = func(f *temporal.Formula) {
		if !seen[f.String()] {
			seen[f.String()], all = true, append(all, f)
			for _, a := range f.Args {
				visit(a)
			}
		}
	}
	for _, w := range problem {
		visit(w.Formula)
	}
	return all
}

// prove reports whether there is a proof for the last goal.
func (p *prover) prove(depth int) bool {
	before := p.Open()
	goal := before.Last()
	// step tries one step, and looks for a proof of all that is left. It also returns the error of the checker.
	step := func(s temporal.Step) (bool, error) {
		if p.tries--; p.tries < 0 {
			return false, nil
		}
		if err := p.Step(s); err != nil {
			return false, err
		}
		for depth > 0 && p.Open().Len() >= before.Len() && p.prove(depth-1) {
		}
		if p.Open().Len() < before.Len() {
			p.used[s.Rule] = true
			return true, nil
		}
		p.Reopen(before)
		return false, nil
	}
	if goal.Nodes > 0 {
		for _, on := range goal.Or {
			if ok, _ := step(temporal.Step{Rule: temporal.Choose, On: on}); ok {
				return true
			}
		}
		for set := uint64(1); set < 1<<goal.Marks; set++ {
			if numbers(goal.Nodes, 1, func(number []uint32) (bool, error) {
				return step(temporal.Step{Rule: temporal.Avoid, Marks: temporal.Set{set}, Number: number})
			}) {
				return true
			}
		}
		return false
	}
	if ok, _ := step(temporal.Step{Rule: temporal.Never}); ok {
		return true
	}
	all := parts(goal.Problem)
	var with []*temporal.Formula
	for _, f := range all {
		if f.Op == temporal.OpAlways || f.Op == temporal.OpEventually {
			with = append(with, f)
		}
	}
	// Each of these has no bit, a free one, or a fixed one. And it has a mark of its own, or not.
	ways := 1
	if len(with) <= 4 {
		for range with {
			ways *= 6
		}
	}
	for way := range ways {
		n := &temporal.Nodes{}
		for _, f := range with {
			switch way % 3 {
			case 1:
				n.Parts = append(n.Parts, f)
			case 2:
				n.Fixed = append(n.Fixed, f)
			}
			if way/3%2 == 1 {
				n.Often = append(n.Often, f)
			}
			way /= 6
		}
		if size := p.states << len(n.Parts); size <= 4 && numbers(size, 0, func(number []uint32) (bool, error) {
			return step(temporal.Step{Rule: temporal.Paths, Nodes: n, Number: number})
		}) {
			return true
		}
	}
	if ok, _ := step(temporal.Step{Rule: temporal.Settle}); ok {
		return true
	}
	for _, rule := range []temporal.Rule{temporal.Either, temporal.Steady} {
		for _, on := range all {
			if ok, _ := step(temporal.Step{Rule: rule, On: on}); ok {
				return true
			}
		}
	}
	return false
}

// numbers tries all numbers from low on for some nodes, until try succeeds. It gives up after an error that does not come from the numbers.
func numbers(size int, low uint32, try func(number []uint32) (bool, error)) bool {
	number := make([]uint32, size)
	for i := range number {
		number[i] = low
	}
	for {
		ok, err := try(slices.Clone(number))
		if ok {
			return true
		}
		if err != nil && !slices.Contains([]string{"a start has no number", "a step leads to a higher number", "a step leads to a node without a number"}, err.Error()) {
			return false
		}
		i := 0
		for ; i < size && int(number[i]) == size; i++ {
			number[i] = low
		}
		if i == size {
			return false
		}
		number[i]++
	}
}

// TestTooManySteps has a proof with one more different step than the checker can count: 2^11 kinds, and all values of 20 bits for each of them.
func TestTooManySteps(t *testing.T) {
	const conditions, bits = 11, 20
	g := &temporal.Graph{Initial: []uint32{0}, To: [][]uint32{nil}, Kinds: [][]uint32{nil}, End: []uint32{0}, Stay: []uint32{0}}
	for kind := range uint64(1 << conditions) {
		g.True = append(g.True, temporal.Set{kind})
	}
	var parts []*temporal.Formula
	for i := range bits {
		parts = append(parts, temporal.Eventually(temporal.Or(temporal.Cond(i%conditions), temporal.Cond((i+1+i/conditions)%conditions))))
	}
	err := check(g, temporal.Not(temporal.And(parts...)), []temporal.Step{{Rule: temporal.Paths, Nodes: &temporal.Nodes{Parts: parts}, Number: slices.Repeat([]uint32{1}, 1<<bits)}})
	if err == nil || err.Error() != "there are too many different steps" {
		t.Error(err)
	}
}

// TestNoWrongProof tries one proof after another for small graphs and formulas, and often all that there are. The checker must not accept any for a property that is false.
func TestNoWrongProof(t *testing.T) {
	for part := range uint64(8) {
		t.Run(fmt.Sprint(part), func(t *testing.T) {
			t.Parallel()
			noWrongProof(t, rand.New(rand.NewPCG(11, part)))
		})
	}
}

func noWrongProof(t *testing.T, r *rand.Rand) {
	count := map[string]int{}
	tried := 0
	for i := range 1500 {
		s := judge.RandomSteps(r, 1+r.IntN(3), 60)
		if i%4 < 2 {
			// So some conditions never come back.
			s.Settle(r)
		}
		g := s.Graph()
		var f *temporal.Formula
		found, ok := false, true
		if i%2 == 0 {
			f = judge.RandomFormula(r, 1+r.IntN(3), false, new([]*temporal.Formula))
			found, ok = judge.Exact(g, f)
		} else {
			// Most of the rules for nodes are about these.
			f = judge.RandomOften(r, 1+r.IntN(2))
			found = judge.Often(g, f)
		}
		if !ok || !found && r.IntN(8) > 0 {
			// Only a few of these are necessary, to see that the prover finds proofs.
			continue
		}
		const tries = 3000
		p := &prover{temporal.NewChecker(g, f, never), g.Len(), tries, map[temporal.Rule]bool{}}
		proven := p.prove(4)
		tried += tries - max(0, p.tries)
		if proven && p.Done() != nil {
			t.Fatalf("%v on %v: a proof is not complete", f, *s)
		}
		if proven && found {
			t.Fatalf("%v on %v: the checker accepts a proof, but it is false", f, *s)
		}
		count[fmt.Sprintf("false: %t, proven: %t", found, proven)]++
		if found && p.tries > 0 {
			count["false, and tried to the end"]++
		}
		if proven {
			for rule := range p.used {
				count[fmt.Sprintf("rule %d", rule)]++
			}
		}
	}
	t.Log(count, tried)
	if count[fmt.Sprintf("rule %d", temporal.Settle)] < 5 {
		t.Errorf("too few proofs with settle: %v", count)
	}
	if count["false: true, proven: false"] < 500 || count["false, and tried to the end"] < 100 || count["false: false, proven: true"] < 50 || tried < 1_000_000 {
		t.Errorf("too few proofs: %v, %d", count, tried)
	}
}

// TestCases checks each step that gives cases with single behaviors: one solves the problem if and only if it solves one of the cases.
func TestCases(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(12, 1))
	count := map[string]int{}
	for i := range 30000 {
		s := judge.RandomSteps(r, 1+r.IntN(3), 80)
		f := judge.RandomFormula(r, 1+r.IntN(4), false, new([]*temporal.Formula))
		if i%2 == 0 {
			// So some conditions never come back.
			s.Settle(r)
		}
		if i%3 == 0 {
			// Here, one formula often follows from the others.
			some := []*temporal.Formula{f}
			for range 2 {
				some = append(some, judge.RandomFormula(r, 1+r.IntN(2), false, &some))
			}
			one := func() *temporal.Formula { return some[r.IntN(len(some))] }
			f = temporal.Not(temporal.And(temporal.Or(one(), one(), temporal.And(one(), one())), temporal.Or(one(), one()), one()))
		}
		g := s.Graph()
		l := temporal.Loop{States: []uint32{s.Initial[0]}}
		for range r.IntN(5) {
			at := l.States[len(l.States)-1]
			next := []uint32{at}
			for to, kind := range s.Kinds[at] {
				if kind >= 0 {
					next = append(next, uint32(to))
				}
			}
			l.States = append(l.States, next[r.IntN(len(next))])
		}
		l.Back = r.IntN(len(l.States))
		if !judge.Real(g, l) {
			continue
		}
		solves := func(p []temporal.Want) bool {
			return !slices.ContainsFunc(p, func(w temporal.Want) bool { return judge.Holds(g, w.Formula, l, 0) != w.Value })
		}
		c := temporal.NewChecker(g, f, never)
		want := !judge.Holds(g, f, l, 0)
		for range 6 {
			open := c.Open()
			if solved := slices.ContainsFunc(open.Problems(), solves); solved != want {
				t.Fatalf("%v on %v: that %v solves the problem is %t, and that it solves one of %v is %t", f, *s, l, want, open.Problems(), solved)
			}
			all := append(parts(open.Last().Problem), temporal.Infinitely(temporal.Cond(1)))
			rule := []temporal.Rule{temporal.Never, temporal.Either, temporal.Steady, temporal.Settle}[r.IntN(4)]
			before := open.Last().Problem
			if c.Step(temporal.Step{Rule: rule, On: all[r.IntN(len(all))]}) == nil {
				count[map[temporal.Rule]string{temporal.Never: "never", temporal.Either: "either", temporal.Steady: "steady", temporal.Settle: "settle"}[rule]]++
				if left := c.Open(); rule == temporal.Settle && !slices.EqualFunc(left.Last().Problem, before, func(a, b temporal.Want) bool { return a.Value == b.Value && a.Formula.String() == b.Formula.String() }) {
					count["settled"]++
				}
				if left := c.Open(); rule == temporal.Either && len(left.Problems()) == len(open.Problems()) {
					count["nothing new"]++
				}
			}
			if c.Done() == nil {
				if want {
					t.Fatalf("%v on %v: %v solves the problem, but nothing is left to show", f, *s, l)
				}
				break
			}
		}
	}
	t.Log(count)
	for _, rule := range []string{"never", "either", "steady", "nothing new", "settled"} {
		if count[rule] < 1000 {
			t.Errorf("too few steps: %v", count)
		}
	}
}

// TestWrongLoops compares the checker of a loop with the judge on loops that are right, and on others.
func TestWrongLoops(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(9, 1))
	count := map[string]int{}
	for range 100000 {
		s := judge.RandomSteps(r, 1+r.IntN(4), 40)
		f := judge.RandomFormula(r, 1+r.IntN(4), false, new([]*temporal.Formula))
		l := temporal.Loop{Back: r.IntN(8) - 1}
		at := uint32(r.IntN(len(s.Kinds)))
		if r.IntN(4) > 0 {
			at = 0
		}
		for range r.IntN(9) {
			l.States = append(l.States, at)
			// Most of the states follow each other.
			for {
				at = uint32(r.IntN(len(s.Kinds)))
				if s.Kinds[l.States[len(l.States)-1]][at] >= 0 || r.IntN(10) == 0 {
					break
				}
			}
		}
		g := s.Graph()
		want := "no behavior"
		if judge.Real(g, l) {
			want = "breaks"
			if judge.Holds(g, f, l, 0) {
				want = "true"
			}
		}
		count[want]++
		if err := l.Check(g, f, never); (err == nil) != (want == "breaks") {
			t.Fatalf("%v on %v: %v is %s, but the checker says: %v", f, *s, l, want, err)
		}
	}
	for _, c := range []string{"no behavior", "breaks", "true"} {
		if count[c] < 5000 {
			t.Errorf("too few loops of each kind: %v", count)
		}
	}
}
