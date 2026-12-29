package search

import (
	"errors"
	"fmt"
	"maps"
	"math/bits"
	"math/rand/v2"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

func never(int) error { return nil }

// find returns the behavior that the search finds, or its proof.
func find(g *temporal.Graph, f *temporal.Formula) (loop *temporal.Loop, proof []temporal.Step, err error) {
	loop, err = search(g, f, never, func(s temporal.Step) error {
		s.Number, s.Marks = slices.Clone(s.Number), slices.Clone(s.Marks)
		proof = append(proof, s)
		return nil
	})
	if loop != nil || err != nil {
		proof = nil
	}
	return loop, proof, err
}

// check gives a proof to the checker.
func check(g *temporal.Graph, f *temporal.Formula, proof []temporal.Step) error {
	c := temporal.NewChecker(g, f, never)
	for _, s := range proof {
		s.Number, s.Marks = slices.Clone(s.Number), slices.Clone(s.Marks)
		if err := c.Step(s); err != nil {
			return err
		}
		// These slices are valid only during the call.
		clear(s.Number)
		clear(s.Marks)
	}
	return c.Done()
}

// try searches and compares the answer with the judge. It returns the answer.
func try(t *testing.T, s *judge.Steps, f *temporal.Formula, length int) (*temporal.Loop, []temporal.Step) {
	t.Helper()
	g := s.Graph()
	loop, proof, err := find(g, f)
	if errors.Is(err, temporal.ErrTooLarge) {
		return nil, nil
	}
	if err != nil {
		t.Fatalf("%v on %v: %v", f, *s, err)
	}
	if loop != nil {
		if !judge.Real(g, *loop) || judge.Holds(g, f, *loop, 0) {
			t.Fatalf("%v on %v: %v is no behavior for which it is false", f, *s, *loop)
		}
		if err := loop.Check(g, f, never); err != nil {
			t.Fatalf("%v on %v: %v is right, but the checker says: %v", f, *s, *loop, err)
		}
		if n := shortest(*loop); n < len(loop.States) {
			t.Fatalf("%v on %v: %v is a behavior that %d states can show", f, *s, *loop, n)
		}
		return loop, nil
	}
	if bad, ok := judge.Exact(g, f); ok && bad {
		t.Fatalf("%v on %v: there is a proof, but it is false. The checker says: %v", f, *s, check(g, f, proof))
	}
	if bad, found := judge.Bad(g, f, length); found {
		t.Fatalf("%v on %v: there is a proof, but it is false for %v. The checker says: %v", f, *s, bad, check(g, f, proof))
	}
	if err := check(g, f, proof); err != nil {
		t.Fatalf("%v on %v: the checker does not accept the proof: %v", f, *s, err)
	}
	return nil, proof
}

// shortest returns how many states are enough to show the same behavior. It tries all smaller numbers.
func shortest(l temporal.Loop) int {
	at := func(l temporal.Loop, i int) uint32 {
		if i >= len(l.States) {
			i = l.Back + (i-l.Back)%(len(l.States)-l.Back)
		}
		return l.States[i]
	}
	for n := 1; n < len(l.States); n++ {
		for back := range n {
			o := temporal.Loop{States: l.States[:n], Back: back}
			same := true
			for i := 0; i < 2*len(l.States) && same; i++ {
				same = at(l, i) == at(o, i)
			}
			if same {
				return n
			}
		}
	}
	return len(l.States)
}

// small makes a small graph and a formula.
func small(c judge.Choices) (*judge.Steps, *temporal.Formula) {
	s := judge.RandomSteps(c, 1+c.IntN(4), 40)
	switch c.IntN(5) {
	case 0:
		return s, judge.RandomOften(c, 1+c.IntN(3))
	case 1:
		// Some conditions never come back, so the rule "settle" has something to do.
		s.Settle(c)
		return s, judge.RandomCases(c)
	}
	return s, judge.RandomFormula(c, 1+c.IntN(4), false, new([]*temporal.Formula))
}

// TestSearch compares random formulas on small graphs with the judge.
func TestSearch(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(1, 1))
	count := map[string]int{}
	for range 70000 {
		s, f := small(r)
		switch loop, proof := try(t, s, f, 4); {
		case loop != nil:
			count["false"]++
		case proof != nil:
			for _, rule := range rules(proof) {
				count[rule]++
			}
			count["true"]++
		default:
			count["too large"]++
		}
	}
	t.Log(count)
	for _, c := range []string{"false", "true", "either", "steady", "settle", "paths", "avoid", "choose"} {
		if count[c] < 50 {
			t.Errorf("only %d of the formulas are %s", count[c], c)
		}
	}
	if count["too large"] > 700 {
		t.Errorf("%d formulas are too large", count["too large"])
	}
}

// ruleNames has the name of each rule.
var ruleNames = []string{temporal.Never: "never", temporal.Either: "either", temporal.Steady: "steady", temporal.Settle: "settle", temporal.Paths: "paths", temporal.Avoid: "avoid", temporal.Choose: "choose"}

// rules returns the names of the rules in a proof, each of them once.
func rules(proof []temporal.Step) (names []string) {
	seen := map[string]bool{}
	for i, s := range proof {
		seen[ruleNames[s.Rule]] = true
		if s.Rule == temporal.Avoid {
			switch last := proof[i-1]; {
			case last.Rule == temporal.Avoid && len(s.Number) <= len(last.Number) && !last.Marks.Meets(s.Marks):
				seen["avoid in avoid"] = true
			case last.Rule == temporal.Choose:
				seen["avoid after choose"] = true
			}
		}
	}
	return slices.Collect(maps.Keys(seen))
}

// TestOften compares formulas about what happens infinitely often with the exact judge. There, a loop of any length counts.
func TestOften(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(2, 1))
	count := map[string]int{}
	for range 50000 {
		s := judge.RandomSteps(r, 1+r.IntN(3), 60)
		f := judge.RandomOften(r, 1+r.IntN(3))
		if r.IntN(3) == 0 {
			// With several of these, the search must avoid one mark after another.
			var fair []*temporal.Formula
			for range 2 + r.IntN(4) {
				fair = append(fair, temporal.StrongFair(temporal.Cond(r.IntN(judge.Conditions)), temporal.Cond(r.IntN(judge.Conditions))))
			}
			f = temporal.Implies(temporal.And(fair...), f)
		}
		loop, proof := try(t, s, f, 3)
		want := judge.Often(s.Graph(), f)
		count[fmt.Sprint(want)]++
		if proof != nil {
			for _, rule := range rules(proof) {
				count[rule]++
			}
		}
		if (loop != nil) != want {
			t.Fatalf("%v on %v: found %v, but that there is one is %t", f, *s, loop, want)
		}
	}
	t.Log(count)
	for _, c := range []string{"false", "true", "avoid", "avoid in avoid", "choose", "avoid after choose"} {
		if count[c] < 100 {
			t.Errorf("only %d of the formulas are %s", count[c], c)
		}
	}
}

// TestLarge has graphs with many states, where the components are in each other in many ways. The judge cannot try all behaviors there, but the checkers check each answer.
func TestLarge(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(3, 1))
	count := map[bool]int{}
	for range 1500 {
		states := 20 + r.IntN(150)
		s := judge.RandomSteps(r, states, 0)
		for range states * (1 + r.IntN(2)) {
			from := r.IntN(states)
			// Most steps go only a little forwards or back.
			to := min(states-1, max(0, from+r.IntN(9)-5))
			if r.IntN(10) == 0 {
				to = r.IntN(states)
			}
			if s.Kinds[from][to] < 0 {
				s.Kinds[from][to] = r.IntN(1<<(judge.Conditions-1))<<1 | s.Kinds[from][from]&1
			}
		}
		var fair []*temporal.Formula
		for range 1 + r.IntN(3) {
			p, q := temporal.Cond(r.IntN(judge.Conditions)), temporal.Cond(r.IntN(judge.Conditions))
			fair = append(fair, []*temporal.Formula{temporal.WeakFair(p, q), temporal.StrongFair(p, q), temporal.Eventually(temporal.Always(temporal.Or(p, temporal.Not(q))))}[r.IntN(3)])
		}
		f := temporal.Implies(temporal.And(fair...), judge.RandomFormula(r, 2, false, new([]*temporal.Formula)))
		loop, _ := try(t, s, f, 1)
		count[loop != nil]++
	}
	if count[true] < 300 || count[false] < 300 {
		t.Errorf("too few different answers: %v", count)
	}
}

// damage changes one step of a proof a little. It shares nothing with the old one that it changes.
func damage(c judge.Choices, proof []temporal.Step) []temporal.Step {
	proof = slices.Clone(proof)
	i := c.IntN(len(proof))
	s := &proof[i]
	switch what := c.IntN(12); {
	case what == 0:
		return slices.Delete(proof, i, i+1)
	case what == 1:
		return slices.Insert(proof, i, *s)
	case what == 2:
		j := c.IntN(len(proof))
		proof[i], proof[j] = proof[j], proof[i]
	case what == 3:
		s.Rule = temporal.Rule(c.IntN(len(ruleNames) + 1))
	case what == 4 && s.On != nil:
		s.On = change(c, s.On)
	case what == 5:
		// This changes a mark, or the number of words.
		s.Marks = append(slices.Clone(s.Marks), make(temporal.Set, max(0, 1+c.IntN(8)/7-len(s.Marks)))...)
		s.Marks[c.IntN(len(s.Marks))] ^= 1 << c.IntN(6)
	case what < 9 && s.Nodes != nil:
		// This takes a formula away, adds one, or moves one to another list.
		d := *s.Nodes
		s.Nodes = &d
		lists := []*[]*temporal.Formula{&d.Parts, &d.Fixed, &d.Often}
		from, to := lists[c.IntN(3)], lists[c.IntN(3)]
		if len(*from) == 0 {
			break
		}
		j := c.IntN(len(*from))
		f := (*from)[j]
		if c.IntN(3) > 0 {
			*from = slices.Delete(slices.Clone(*from), j, j+1)
		}
		if c.IntN(3) > 0 {
			*to = slices.Insert(slices.Clone(*to), c.IntN(len(*to)+1), f)
		}
	default:
		s.Number = damageNumber(c, s.Number)
	}
	return proof
}

func damageNumber(c judge.Choices, number []uint32) []uint32 {
	number = slices.Clone(number)
	if len(number) == 0 {
		return number
	}
	switch i := c.IntN(len(number)); c.IntN(4) {
	case 0:
		number[i] = 0
	case 1:
		number[i]++
	case 2:
		number[i] = number[c.IntN(len(number))]
	default:
		for j := range number {
			number[j] = min(number[j], uint32(1+c.IntN(4)))
		}
	}
	return number
}

// tryWrong gives the checker a proof for another graph or another formula, or one that is damaged. It must not accept it if the property is false. It returns whether the checker accepts it.
func tryWrong(t *testing.T, c judge.Choices, s *judge.Steps, f *temporal.Formula, p []temporal.Step) (accepted, isFalse bool) {
	t.Helper()
	switch c.IntN(3) {
	case 0:
		// One more step, or one with other conditions.
		other := &judge.Steps{Initial: s.Initial}
		for _, row := range s.Kinds {
			other.Kinds = append(other.Kinds, slices.Clone(row))
		}
		from, to := c.IntN(len(s.Kinds)), c.IntN(len(s.Kinds))
		other.Kinds[from][to] = c.IntN(1<<(judge.Conditions-1))<<1 | s.Kinds[from][from]&1
		s = other
	case 1:
		f = change(c, f)
	default:
		p = damage(c, p)
	}
	g := s.Graph()
	accepted = check(g, f, p) == nil
	bad, found := judge.Bad(g, f, 4)
	if exact, ok := judge.Exact(g, f); ok {
		found = exact
	}
	if accepted && found {
		t.Fatalf("%v on %v: the checker accepts a proof, but it is false for %v", f, *s, bad)
	}
	return accepted, found
}

// change returns a formula with a change in one place.
func change(c judge.Choices, f *temporal.Formula) *temporal.Formula {
	n := *f
	if len(f.Args) > 0 && c.IntN(3) > 0 {
		n.Args = slices.Clone(f.Args)
		i := c.IntN(len(n.Args))
		n.Args[i] = change(c, n.Args[i])
		return &n
	}
	switch f.Op {
	case temporal.OpCond:
		return temporal.Not(f)
	case temporal.OpAnd:
		n.Op = temporal.OpOr
	case temporal.OpOr:
		n.Op = temporal.OpAnd
	case temporal.OpAlways:
		n.Op = temporal.OpEventually
	case temporal.OpEventually:
		n.Op = temporal.OpAlways
	case temporal.OpNot:
		return f.Args[0]
	}
	return &n
}

// TestWrongProofs shows that the checker finds mistakes in proofs.
func TestWrongProofs(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(4, 1))
	count := map[string]int{}
	for range 30000 {
		s, f := small(r)
		_, proof, err := find(s.Graph(), f)
		if err != nil || proof == nil {
			continue
		}
		for range 3 {
			accepted, isFalse := tryWrong(t, r, s, f, proof)
			count[fmt.Sprintf("accepted: %t, false: %t", accepted, isFalse)]++
		}
	}
	t.Log(count)
	if count["accepted: false, false: true"] < 3000 {
		t.Errorf("too few proofs of what is false: %v", count)
	}
}

// FuzzSearch does the same as TestSearch and TestWrongProofs with the choices of the fuzzing engine.
func FuzzSearch(f *testing.F) {
	r := rand.New(rand.NewPCG(5, 1))
	for range 200 {
		b := make([]byte, 20+r.IntN(80))
		for i := range b {
			b[i] = byte(r.IntN(256))
		}
		f.Add(b)
	}
	f.Fuzz(func(t *testing.T, b []byte) {
		c := (*judge.Bytes)(&b)
		s, p := small(c)
		if _, proof := try(t, s, p, 4); proof != nil {
			for range 4 {
				tryWrong(t, c, s, p, proof)
			}
		}
	})
}

// TestUnfair compares the states after which nothing is fair with the exact judge.
func TestUnfair(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(10, 1))
	count := map[int]int{}
	for range 20000 {
		s := judge.RandomSteps(r, 1+r.IntN(5), 35)
		s.Initial = s.Initial[:1]
		reached := []uint32{0}
		for i := 0; i < len(reached); i++ {
			for to, kind := range s.Kinds[reached[i]] {
				if kind >= 0 && !slices.Contains(reached, uint32(to)) {
					reached = append(reached, uint32(to))
				}
			}
		}
		if len(reached) < len(s.Kinds) {
			// The search counts on it that a path leads to each state.
			continue
		}
		var fair []*temporal.Formula
		for range r.IntN(4) {
			p, q := temporal.Cond(r.IntN(judge.Conditions)), temporal.Cond(r.IntN(judge.Conditions))
			fair = append(fair, []*temporal.Formula{temporal.WeakFair(p, q), temporal.StrongFair(p, q)}[r.IntN(2)])
		}
		f := temporal.And(fair...)
		path, err := Unfair(s.Graph(), f, never)
		if err != nil {
			t.Fatal(err)
		}
		unfair := func(state uint32) bool {
			g := s.Graph()
			g.Initial = []uint32{state}
			return !judge.Often(g, temporal.Not(f))
		}
		// Some shortest path is right, and no state that is nearer can be one.
		want := -1
		seen, now := map[uint32]bool{}, s.Initial
		for depth := 1; len(now) > 0 && want < 0; depth++ {
			var next []uint32
			for _, v := range now {
				if seen[v] {
					continue
				}
				seen[v] = true
				if unfair(v) {
					want = depth
				}
				for to, kind := range s.Kinds[v] {
					if kind >= 0 {
						next = append(next, uint32(to))
					}
				}
			}
			now = next
		}
		count[want]++
		if want < 0 && path != nil || want >= 0 && (len(path) != want || !unfair(path[want-1]) || !judge.Real(s.Graph(), temporal.Loop{States: path, Back: len(path) - 1})) {
			t.Fatalf("%v on %v: %v, want a path with %d states", f, *s, path, want)
		}
	}
	for _, depth := range []int{-1, 1, 2, 3} {
		if count[depth] < 50 {
			t.Errorf("too few different answers: %v", count)
		}
	}
	if _, err := Unfair(judge.RandomSteps(r, 1, 0).Graph(), temporal.Eventually(temporal.Cond(1)), never); err == nil {
		t.Error("eventually is no fairness")
	}
}

// few returns a stop that ends what takes too long. It counts the questions, and so does not depend on the machine.
func few() temporal.Stop {
	asked := 0
	return func(int) error {
		if asked++; asked > 1000 {
			return errors.New("this takes too long")
		}
		return nil
	}
}

// forAll returns an "and" of formulas.
func forAll(n int, f func(i int) *temporal.Formula) *temporal.Formula {
	var fs []*temporal.Formula
	for i := range n {
		fs = append(fs, f(i))
	}
	return temporal.And(fs...)
}

// answers is an assumption that needs two bits, and only one in each of its cases.
func answers(p, q, r, s *temporal.Formula) *temporal.Formula {
	return temporal.Implies(temporal.Infinitely(temporal.And(p, temporal.Eventually(q))), temporal.Infinitely(temporal.And(r, temporal.Eventually(s))))
}

// ring is a graph in which the behavior goes through all states again and again. The step from state i to the next one has the condition i.
func ring(states int) *temporal.Graph {
	g := &temporal.Graph{Initial: []uint32{0}}
	for i := range states {
		set := temporal.NewSet(states)
		set.Add(i)
		g.True = append(g.True, set)
		judge.Add(g, uint32(states), uint32((i+1)%states), uint32(i))
	}
	g.True = append(g.True, temporal.NewSet(states))
	return g
}

// TestTooLarge has properties that need too much. They must end with an error at once, and not with an answer or without an end.
func TestTooLarge(t *testing.T) {
	t.Parallel()
	cond := temporal.Cond

	served := func(i int) *temporal.Formula { return temporal.LeadsTo(cond(i), cond((i+1)%5)) }
	// Each of these is one more formula with a bit, and of no use for a split.
	different := func(i int) *temporal.Formula { return temporal.Eventually(temporal.And(cond(i%5), cond(i/5))) }
	promises := func(n int) *temporal.Formula {
		return forAll(n, func(i int) *temporal.Formula { return temporal.Always(temporal.Or(cond(i%3), different(i))) })
	}
	deep := temporal.Infinitely(cond(0))
	for i := range 40 {
		deep = temporal.Eventually(temporal.And(cond(i%5), temporal.Always(temporal.Or(deep, cond((i+2)%5)))))
	}
	large := manyInitial(1 << 15)
	large.Initial = nil
	strong := func(n int) *temporal.Formula {
		return forAll(n, func(i int) *temporal.Formula { return answers(cond(i), cond(i+50), cond(i+100), cond(i+150)) })
	}
	for _, c := range []struct {
		name string
		g    *temporal.Graph
		f    *temporal.Formula
		want string
	}{
		{"problems", ring(28), temporal.Not(forAll(14, func(i int) *temporal.Formula {
			return temporal.Or(temporal.Always(cond(2*i)), temporal.Always(cond(2*i+1)))
		})), "more than 10000 problems"},
		{"bits", ring(5), temporal.Not(promises(17)), "it needs 17 bits"},
		{"nodes", large, temporal.Not(promises(16)), "it needs 16 bits"},
		{"a deep formula", ring(5), temporal.Not(deep), "bits"},
		{"different steps", manyKinds(1 << 11), temporal.Not(forAll(16, func(i int) *temporal.Formula {
			return temporal.Always(temporal.Or(cond(i%3), temporal.Eventually(cond(i))))
		})), "it has 2048 different steps"},
		// Without the marks, this would be small enough: they need two words for each different step.
		{"different steps with many marks", manyKinds(1 << 11), temporal.Not(temporal.And(
			forAll(15, func(i int) *temporal.Formula {
				return temporal.Always(temporal.Or(cond(i%3), temporal.Eventually(cond(i))))
			}),
			forAll(50, func(i int) *temporal.Formula {
				return temporal.Infinitely(temporal.And(cond(i%11), cond((i+1+i/11)%11)))
			}),
		)), "it has 2048 different steps and needs 15 bits and 65 marks"},
		{"a few assumptions", ring(200), temporal.Not(strong(50)), "it needs 99 bits"},
		// Splits help, but there are too many problems at the end.
		{"assumptions near the limit", ring(200), temporal.Not(strong(20)), "it needs 39 bits"},
		{"the same after something that is not too large", ring(200), temporal.And(temporal.Implies(temporal.And(strong(2), temporal.Infinitely(cond(0))), temporal.Infinitely(cond(1))), temporal.Not(strong(20))), "it needs 40 bits"},
		{"assumptions", ring(100), temporal.Not(forAll(1000, func(i int) *temporal.Formula {
			return answers(cond(i%100), cond((i/100+i+1)%100), cond((i/100+i+2)%100), cond((i/100+i+3)%100))
		})), "bits"},
	} {
		_, err := search(c.g, c.f, few(), func(temporal.Step) error { return nil })
		if !errors.Is(err, temporal.ErrTooLarge) || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v, want: %s", c.name, err, c.want)
		}
		// Another problem has a solution all the same, whatever the order, and also if there is a proof for one before it.
		isTrue := temporal.Always(temporal.Not(temporal.And(cond(0), cond(1))))
		if _, err := Decide(c.g, temporal.And(c.f, isTrue), never); !errors.Is(err, temporal.ErrTooLarge) {
			t.Errorf("%s, and a proof: %v", c.name, err)
		}
		for _, f := range []*temporal.Formula{temporal.And(c.f, temporal.Always(cond(0))), temporal.And(temporal.Always(cond(0)), c.f), temporal.And(c.f, isTrue, temporal.Always(cond(0))), temporal.And(temporal.And(c.f, isTrue), temporal.Always(cond(0)))} {
			if c.name == "problems" || len(c.g.Initial) == 0 {
				// There is nothing after the last problem.
				continue
			}
			if loop, err := Decide(c.g, f, never); loop == nil || err != nil {
				t.Errorf("%s: %v, %v, want a violation", c.name, loop, err)
			}
		}
	}

	// With many goals, the search gives up to count the cases of each.
	goals := forAll(100, func(i int) *temporal.Formula { return temporal.LeadsTo(cond(i), cond(i+1)) })
	if _, err := search(ring(200), temporal.Implies(strong(25), goals), few(), func(temporal.Step) error { return nil }); !errors.Is(err, temporal.ErrTooLarge) {
		t.Errorf("many goals: %v", err)
	}

	// One bit less is fine, and many formulas that stay true or false need none.
	for _, f := range []*temporal.Formula{promises(12), forAll(12, served), forAll(100, func(i int) *temporal.Formula { return temporal.Always(temporal.Or(cond(i%5), cond(i/5%5), cond(i%4))) })} {
		if _, err := Decide(ring(5), temporal.Not(f), never); err != nil {
			t.Error(err)
		}
	}
}

// TestTable has a problem with one mark more than fits into a word, and a table that is not too large. The marks are only a small part of the table, so this mark must not take half of the different steps away. The test stops as soon as there is a table, since it would take some GB.
func TestTable(t *testing.T) {
	enough := errors.New("enough")
	_, err := Decide(manyKinds(1500), temporal.Not(temporal.And(
		forAll(15, func(i int) *temporal.Formula {
			return temporal.Always(temporal.Or(temporal.Cond(i%3), temporal.Eventually(temporal.Cond(i))))
		}),
		forAll(50, func(i int) *temporal.Formula {
			return temporal.Infinitely(temporal.And(temporal.Cond(i%11), temporal.Cond((i+1+i/11)%11)))
		}),
	)), func(int) error { return enough })
	if err != enough {
		t.Error(err)
	}
}

// TestOneIsFalse has properties with several parts. One of them is false, and goint finds the violation although others are too large.
func TestOneIsFalse(t *testing.T) {
	t.Parallel()
	and, or, not, implies, infinitely := temporal.And, temporal.Or, temporal.Not, temporal.Implies, temporal.Infinitely
	// Only condition 1 is true, on the only step.
	g := &temporal.Graph{Initial: []uint32{0}, True: []temporal.Set{temporal.NewSet(1000)}}
	g.True[0].Add(1)
	judge.Add(g, 0, 0, 0)
	cond := temporal.Cond
	strong := func(first, n int) *temporal.Formula {
		return forAll(n, func(i int) *temporal.Formula {
			return answers(cond(first+i), cond(first+i+50), cond(first+i+100), cond(first+i+150))
		})
	}
	// These are true. After some splits, the first one is small enough. The others have more than 16 bits in each case.
	fits, large, larger := not(and(strong(200, 9), infinitely(cond(2)))), not(and(strong(400, 40), infinitely(cond(2)))), not(and(strong(600, 45), infinitely(cond(2))))
	// These are false, and the second one needs splits.
	isFalse, splits := implies(temporal.WeakFair(cond(1), cond(1)), temporal.Eventually(temporal.Always(cond(3)))), not(strong(200, 9))
	// own is a formula that is no steady one, so it gets a problem of its own at once.
	own := func(f *temporal.Formula, c int) *temporal.Formula { return or(f, cond(c)) }
	for _, c := range []struct {
		name string
		f    *temporal.Formula
	}{
		{"two parts", and(large, isFalse)},
		{"the other order", and(isFalse, large)},
		{"three parts", and(large, larger, isFalse)},
		{"three parts, one by one", and(and(large, larger), isFalse)},
		{"the last two together", and(large, and(larger, isFalse))},
		{"in pairs", and(and(large, larger), and(larger, isFalse))},
		{"below an assumption", implies(infinitely(cond(1)), and(and(large, larger), isFalse))},
		{"after one that fits", and(own(fits, 4), own(large, 5), own(isFalse, 6))},
		{"one that needs splits", and(own(large, 4), own(splits, 5))},
	} {
		loop, err := Decide(g, c.f, never)
		if err != nil || loop == nil {
			t.Errorf("%s: %v, %v, want a violation", c.name, loop, err)
		} else if !judge.Real(g, *loop) || judge.Holds(g, c.f, *loop, 0) {
			t.Errorf("%s: %v is no violation", c.name, *loop)
		}
	}
	// All of them together are not false.
	if _, err := Decide(g, and(own(fits, 4), own(large, 5)), never); !errors.Is(err, temporal.ErrTooLarge) {
		t.Errorf("no violation: %v", err)
	}
}

// TestOrder writes the same assumptions in different ways. The answer must not depend on it.
func TestOrder(t *testing.T) {
	t.Parallel()
	const n = 24
	g := &temporal.Graph{Initial: []uint32{0}, True: []temporal.Set{temporal.NewSet(3 * n)}}
	judge.Add(g, 0, 0, 0)
	up := func(p int) *temporal.Formula { return temporal.Always(temporal.Cond(p)) }
	var correct, pairs, distance, copies []*temporal.Formula
	for p := range n {
		correct = append(correct, temporal.Implies(up(p), temporal.WeakFair(temporal.Cond(n+p), temporal.Cond(2*n+p))))
		for q := range n {
			if p != q {
				pairs = append(pairs, temporal.Or(up(p), up(q)))
			}
		}
		if p%2 == 0 {
			copies = append(copies, temporal.Or(up(p), up(p+1)))
		}
	}
	for d := 1; d < n; d++ {
		for p := range n {
			distance = append(distance, temporal.Or(up(p), up((p+d)%n)))
		}
	}
	// The same as an "or" of all ways to make it true, and one that decides about each process.
	down := func(p int) *temporal.Formula { return temporal.Always(temporal.Not(temporal.Cond(p))) }
	var ways, sets, links []*temporal.Formula
	for q := range n {
		ways = append(ways, forAll(n, func(p int) *temporal.Formula {
			if p == q {
				return temporal.True
			}
			return up(p)
		}))
		links = append(links, temporal.Or(up(q), down(q)))
	}
	for i := range 3 {
		sets = append(sets, forAll(n, func(p int) *temporal.Formula {
			if p%3 == i {
				return up(p)
			}
			return down(p)
		}))
	}
	r := rand.New(rand.NewPCG(1, 2))
	mixed, all := slices.Clone(pairs), append(slices.Clone(pairs), correct...)
	r.Shuffle(len(mixed), func(i, j int) { mixed[i], mixed[j] = mixed[j], mixed[i] })
	r.Shuffle(len(all), func(i, j int) { all[i], all[j] = all[j], all[i] })
	and := temporal.And
	for _, c := range []struct {
		name    string
		assumed *temporal.Formula
	}{
		{"at most one crashes, and the correct ones are fair", and(and(pairs...), and(correct...))},
		{"the correct ones are fair, and at most one crashes", and(and(correct...), and(pairs...))},
		{"one may crash, and the correct ones are fair", and(temporal.Or(ways...), and(correct...))},
		{"the correct ones are fair, and one may crash", and(and(correct...), temporal.Or(ways...))},
		{"one of three sets, and each link stays as it is", and(temporal.Or(sets...), and(links...))},
		{"each link stays as it is, and one of three sets", and(and(links...), temporal.Or(sets...))},
		{"pairs by distance", and(distance...)},
		{"pairs in any order", and(mixed...)},
		{"one of two copies stays, and at most one crashes", and(and(copies...), and(pairs...))},
		{"all in any order", and(all...)},
	} {
		// The assumption is false here, but goint must look at each case for that.
		steps := 0
		loop, err := search(g, temporal.Implies(c.assumed, temporal.False), few(), func(temporal.Step) error { steps++; return nil })
		if loop != nil || err != nil {
			t.Errorf("%s: %v, %v", c.name, loop, err)
		}
		t.Logf("%s: %d steps", c.name, steps)
		if most := 40 * n * n; steps > most {
			t.Errorf("%s: %d steps", c.name, steps)
		}
		if _, err := Decide(g, temporal.Implies(c.assumed, temporal.False), never); err != nil {
			t.Errorf("%s: %v", c.name, err)
		}
	}
}

// TestSplit has properties with an answer only because goint looks at one part after the other: together, all parts need too many bits, or many more nodes.
func TestSplit(t *testing.T) {
	t.Parallel()
	const n = 70
	g := ring(n)
	cond, infinitely := temporal.Cond, temporal.Infinitely
	all := func(f func(p int) *temporal.Formula) *temporal.Formula { return forAll(n, f) }
	next := func(p int) *temporal.Formula { return cond((p + 1) % n) }
	fair := infinitely(cond(0))
	var several, rare []*temporal.Formula
	for p := range 12 {
		several = append(several, temporal.Eventually(temporal.Always(temporal.Implies(cond(p), temporal.Eventually(next(p))))))
		rare = append(rare, cond(n+p))
	}
	one := &temporal.Graph{Initial: []uint32{0}, True: []temporal.Set{temporal.NewSet(1000)}}
	judge.Add(one, 0)
	// pairs returns a formula for each of some pairs of conditions. No two pairs have the same mark.
	pairs := func(first, count int, f func(a, b *temporal.Formula) *temporal.Formula) (fs []*temporal.Formula) {
		often := func(i int) *temporal.Formula { return infinitely(temporal.Or(cond(i%n), cond(i/n))) }
		for i := first; i < first+count; i++ {
			fs = append(fs, f(often(2*i), often(2*i+1)))
		}
		return fs
	}
	and := func(a, b *temporal.Formula) *temporal.Formula { return temporal.And(a, b) }
	many := temporal.And(pairs(300, 101, temporal.Implies)...)
	// Each of these needs two bits.
	var bits []*temporal.Formula
	for p := range 17 {
		bits = append(bits, infinitely(temporal.And(cond(p), temporal.Always(cond(p+1)))))
	}
	for _, c := range []struct {
		name string
		f    *temporal.Formula
		// steps is how many steps of a proof there can be, and nodes how many numbers they can have.
		steps, nodes int
	}{
		{"at some time, p is always answered", all(func(p int) *temporal.Formula {
			return temporal.Eventually(temporal.Always(temporal.Implies(cond(p), temporal.Eventually(next(p)))))
		}), 10 * n, 10 * n * n},
		{"the same for a few, so that all of them have a place in one problem", temporal.And(several...), 10 * n, 10 * n * n},
		{"none of many conditions that are never true", temporal.Not(temporal.Eventually(temporal.Or(rare...))), 2, 10 * n},
		{"p comes again and again if the next one does", all(func(p int) *temporal.Formula {
			return temporal.Implies(infinitely(next(p)), infinitely(cond(p)))
		}), 10 * n, 10 * n * n},
		{"the same as and", all(func(p int) *temporal.Formula {
			return temporal.Not(temporal.And(infinitely(next(p)), temporal.Not(infinitely(cond(p)))))
		}), 10 * n, 10 * n * n},
		{"the next one if and only if p", all(func(p int) *temporal.Formula {
			return temporal.Iff(infinitely(cond(p)), infinitely(next(p)))
		}), 20 * n, 10 * n * n},
		{"many pairs, and strong fairness of 31 others", temporal.Implies(temporal.And(pairs(1, 31, temporal.Implies)...), many), 2000, 2000 * n},
		{"many pairs, and one of 32 others", temporal.Implies(temporal.Or(pairs(1, 32, and)...), many), 20000, 10000 * n},
		{"only one of two parts is too large", temporal.And(temporal.Not(temporal.And(pairs(1, 34, temporal.Implies)...)), temporal.Not(temporal.And(pairs(1, 60, temporal.Implies)...))), 300, 300 * n},
		{"each case has just as many bits as there can be", temporal.Not(temporal.And(append(bits[2:], temporal.Or(bits[:2]...))...)), 10, 10 * n << 16},
	} {
		// A behavior can stay in any state, so nothing is certain without fairness.
		for _, f := range []*temporal.Formula{temporal.Implies(fair, c.f), c.f} {
			steps, nodes := 0, 0
			loop, err := search(g, f, never, func(s temporal.Step) error {
				steps, nodes = steps+1, nodes+len(s.Number)
				return nil
			})
			if err != nil {
				t.Errorf("%s: %v", c.name, err)
				continue
			}
			t.Logf("%s: violated: %t, %d steps with %d numbers", c.name, loop != nil, steps, nodes)
			if steps > c.steps || nodes > c.nodes {
				t.Errorf("%s: a proof with %d steps and %d numbers", c.name, steps, nodes)
			}
			for _, g := range []*temporal.Graph{g, one} {
				if _, err := Decide(g, f, never); err != nil {
					t.Errorf("%s: %v", c.name, err)
				}
			}
		}
	}
}

// TestPlan compares the marks to avoid with those that docs/temporal.md says: each one that some step has, and with which the steps rule out the condition.
func TestPlan(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(11, 1))
	avoided, plans := 0, 0
	for range 20_000 {
		var demands []*temporal.Formula
		for range 1 + r.IntN(4) {
			demands = append(demands, judge.RandomOften(r, 1+r.IntN(2)))
		}
		s := &searcher{terms: newTerms(), graph: judge.RandomSteps(r, 1, 0).Graph(), stop: never}
		p := s.problem(want{s.of(temporal.And(demands...)), true})
		if p == nil {
			continue
		}
		l := s.layout(p)
		if len(l.parts) > 2 {
			continue
		}
		n, err := s.nodes(l)
		if err != nil {
			t.Fatal(err)
		}
		c := n.root
		marks := n.free + len(n.often)
		for range 5 {
			// Some more marks must occur, or must not.
			yes, no, all, some := slices.Clone(c.yes), slices.Clone(c.no), n.newMarks(), n.newMarks()
			for mark := range marks {
				switch r.IntN(8) {
				case 0:
					yes.Add(mark)
				case 1:
					no.Add(mark)
				}
				switch r.IntN(4) {
				case 0:
					all.Add(mark)
					some.Add(mark)
				case 1, 2:
					some.Add(mark)
				}
			}
			d := n.condition(yes, no, c.or)
			p, err := n.plan(d, some, all)
			if err != nil {
				t.Fatal(err)
			}
			if p.value != unknown {
				continue
			}
			plans++
			for mark := range marks {
				with := slices.Clone(all)
				with.Add(mark)
				is, should := p.avoid != nil && p.avoid.Has(mark), some.Has(mark) && n.value(d, with, some) == isFalse
				if is != should {
					t.Fatalf("%v with yes %b, no %b, some %b and all %b: avoid mark %d: %t, want: %t", demands, yes, no, some, all, mark, is, should)
				}
				if is {
					avoided++
				}
			}
		}
	}
	if plans < 1000 || avoided < 1000 {
		t.Errorf("only %d plans, with %d marks to avoid", plans, avoided)
	}
}

// TestAvoidAll has many actions that are never fair. The proof avoids all of them at once.
func TestAvoidAll(t *testing.T) {
	const n = 40
	fair := []*temporal.Formula{temporal.Infinitely(temporal.Cond(0))}
	for i := 1; i <= n/2; i++ {
		fair = append(fair, temporal.StrongFair(temporal.Cond(i), temporal.Cond(n+i)))
	}
	_, proof, err := find(ring(n), temporal.Not(temporal.And(fair...)))
	if err != nil || len(proof) != 2 || len(proof[1].Marks) != 1 || bits.OnesCount64(proof[1].Marks[0]) != n/2 {
		t.Errorf("a proof with %d steps, %v", len(proof), err)
	}
}

// TestShared has formulas that share their parts: written out, they would have millions of letters.
func TestShared(t *testing.T) {
	g := ring(3)
	each := func(c int) *temporal.Formula { return temporal.Always(temporal.Cond(c)) }
	both := temporal.And(each(0), each(1))
	for range 40 {
		both = temporal.And(both, both)
	}
	if _, err := Decide(g, temporal.Not(temporal.And(both, temporal.Or(both, each(2)))), few()); err != nil {
		t.Error(err)
	}
	for name, of := range map[string]func(c int) *temporal.Formula{
		"steady":     func(c int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(c)) },
		"conditions": temporal.Cond,
	} {
		twice := temporal.And(of(0), of(1))
		for range 40 {
			twice = temporal.And(twice, twice)
		}
		// The second formula follows from the first one.
		if _, err := Decide(g, temporal.Not(temporal.And(temporal.Always(twice), temporal.Or(temporal.Always(twice), temporal.Always(of(2))))), few()); err != nil {
			t.Errorf("%s, twice: %v", name, err)
		}
		f := of(0)
		for i := range 40 {
			f = temporal.Iff(f, of(i%3))
		}
		for _, f := range []*temporal.Formula{f, temporal.Always(f), temporal.Infinitely(f), temporal.Not(temporal.Infinitely(f)), temporal.Implies(temporal.Always(f), temporal.Eventually(f))} {
			if _, err := Decide(g, f, few()); err != nil {
				t.Errorf("%s: %v", name, err)
			}
		}
	}
}

// TestShortLoop has violations with a loop that is short in one way or another.
func TestShortLoop(t *testing.T) {
	// The behavior goes around, and can leave the ring after the first state. After that, it can only stay.
	left := &temporal.Graph{Initial: []uint32{0}, True: ring(11).True}
	for s := range uint32(10) {
		if s == 0 {
			judge.Add(left, 11, 1, 0, 10, 0)
		} else {
			judge.Add(left, 11, (s+1)%10, s)
		}
	}
	judge.Add(left, 10)
	// The first two states follow each other. From the second one, there is also a way to a state far away.
	far := &temporal.Graph{Initial: []uint32{0}, True: ring(11).True}
	judge.Add(far, 11, 1, 0)
	judge.Add(far, 11, 0, 1, 2, 1)
	for s := uint32(2); s < 10; s++ {
		judge.Add(far, 11, s+1, s)
	}
	judge.Add(far, 10)
	// Two loops go through the first state, a short one and one with condition 3.
	two := (&judge.Steps{Initial: []uint32{0}, Kinds: [][]int{{0, 1 << 1, 1 << 2}, {1 << 1, 0, -1}, {1 << 2, -1, 0}}}).Graph()
	for _, c := range []struct {
		name   string
		g      *temporal.Graph
		f      *temporal.Formula
		states int
	}{
		{"a state to stay in is nearer than the end of the loop", left, temporal.Not(temporal.Or(temporal.Infinitely(temporal.Cond(10)), temporal.Infinitely(temporal.Cond(9)))), 2},
		{"a loop is nearer than a state to stay in", far, temporal.Not(temporal.Or(temporal.Infinitely(temporal.Cond(1)), temporal.Infinitely(temporal.Cond(10)))), 2},
		{"only the loop", left, temporal.Not(temporal.Infinitely(temporal.Cond(9))), 10},
		{"all states of the ring", ring(8), temporal.Not(temporal.And(temporal.Infinitely(temporal.Cond(0)), temporal.Infinitely(temporal.Cond(7)))), 8},
		{"one of two marks is enough", two, temporal.Not(temporal.Or(temporal.Infinitely(temporal.Cond(1)), temporal.Infinitely(temporal.Cond(2)))), 2},
	} {
		loop, err := Decide(c.g, c.f, never)
		if err != nil || loop == nil || len(loop.States) != c.states {
			t.Errorf("%s: %v, %v, want %d states", c.name, loop, err, c.states)
		}
	}
}

// TestManyPairs has formulas of which each alone would be split. All of them together would be too many problems.
func TestManyPairs(t *testing.T) {
	// often returns a formula that is different for each number: some of the 15 ways in which at least one condition is true come again and again.
	often := func(number int) *temporal.Formula {
		var ways []*temporal.Formula
		for way := 1; way < 1<<judge.Conditions; way++ {
			if number>>(way-1)&1 == 0 {
				continue
			}
			var all []*temporal.Formula
			for c := range judge.Conditions {
				if way>>c&1 != 0 {
					all = append(all, temporal.Cond(c))
				} else {
					all = append(all, temporal.Not(temporal.Cond(c)))
				}
			}
			ways = append(ways, temporal.And(all...))
		}
		return temporal.Infinitely(temporal.Or(ways...))
	}
	var some []*temporal.Formula
	number := 0
	for range 10 {
		var pairs []*temporal.Formula
		for range 3 {
			number += 2
			pairs = append(pairs, temporal.And(often(number-1), temporal.Not(often(number))))
		}
		some = append(some, temporal.Or(pairs...))
	}
	// In the only state, no condition is true.
	s := judge.Steps{Initial: []uint32{0}, Kinds: [][]int{{0}}}
	loop, err := Decide(s.Graph(), temporal.Not(temporal.And(some...)), never)
	if loop != nil || err != nil {
		t.Errorf("got %v, %v", loop, err)
	}
}

// TestMemory has searches that would need far more memory if they kept what they will not need again: hundreds of MB, or more than there is.
func TestMemory(t *testing.T) {
	fewParts, few := parts(1<<9, 30)
	manyParts, many := parts(1<<13, 13)
	var long []*temporal.Formula
	for i := range 1000 {
		long = append(long, temporal.LeadsTo(temporal.Cond(1), temporal.Or(temporal.Cond(2), temporal.Cond(4+i))))
	}
	ring := &temporal.Graph{Initial: []uint32{0}, True: []temporal.Set{temporal.NewSet(1100), {1 << 1}}}
	ring.True[1] = append(ring.True[1], ring.True[0][1:]...)
	const states = 1 << 17
	for s := range uint32(states) {
		judge.Add(ring, 0, (s+1)%states, (s+1)/states)
	}
	pairs, _ := parts(1<<14, 14)
	// Each choice for the 9 steady formulas leaves another formula for each client.
	const servers, clients = 9, 200
	one := &temporal.Graph{Initial: []uint32{0}, True: []temporal.Set{temporal.NewSet(2*servers + clients)}}
	judge.Add(one, 0, 0, 0)
	var safe []*temporal.Formula
	for c := range clients {
		one.True[0].Add(c)
		safe = append(safe, temporal.Always(temporal.Implies(temporal.Cond(c), forAll(servers, func(s int) *temporal.Formula {
			one.True[0].Add(clients + s)
			return temporal.Implies(temporal.Infinitely(temporal.Cond(clients+servers+s)), temporal.Cond(clients+s))
		}))))
	}
	chain, chained := sizes{states: 30_000, rings: 1, initial: 1, steps: 1, kinds: 6, fair: 3, bits: 1, nested: 400, goals: 1}.problem()
	defer debug.SetGCPercent(debug.SetGCPercent(20))
	for _, c := range []struct {
		name string
		g    *temporal.Graph
		f    *temporal.Formula
		mb   uint64
	}{
		{"large conditions", fewParts, few, 60},
		{"each component has other marks", manyParts, many, 60},
		// Without the turns, this is false, and the search ends after it has looked at each component once.
		{"an or with many parts for each component", pairs, orders(14).Args[1], 30},
		{"many steady formulas", one, temporal.Implies(temporal.And(safe...), temporal.Always(temporal.Cond(0))), 60},
		// Each of these is inside the one before, and all that they keep is there at the same time.
		{"many strongFair, one inside the other", chain, chained, 30},
		{"a long loop and many formulas", ring, temporal.Implies(temporal.Infinitely(temporal.Cond(1)), temporal.And(long...)), 60},
	} {
		var m runtime.MemStats
		runtime.GC()
		runtime.ReadMemStats(&m)
		before, highest, asked := m.HeapAlloc, m.HeapAlloc, 0
		_, err := Decide(c.g, c.f, func(int) error {
			if asked++; asked%16 == 0 {
				runtime.ReadMemStats(&m)
				highest = max(highest, m.HeapAlloc)
			}
			return nil
		})
		if err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		used := (highest - before) >> 20
		t.Logf("%s: %d MB", c.name, used)
		if used > c.mb {
			t.Errorf("%s: %d MB", c.name, used)
		}
	}
}

// parts is a graph in which the initial state says which processes take part. Then two states follow each other: in one of them, these processes ask, and in the other one, all processes are served. The property is that each one that asks again and again is served, if one of any two gets served.
func parts(sets uint32, processes int) (*temporal.Graph, *temporal.Formula) {
	g := &temporal.Graph{}
	for set := range sets {
		if bits.OnesCount32(set) == 1 {
			// Nobody says that a process gets served if it is alone.
			continue
		}
		asks := uint32(len(g.True))
		g.True = append(g.True, temporal.Set{uint64(set)}, temporal.Set{(1<<processes - 1) << processes})
		g.Initial = append(g.Initial, asks)
		judge.Add(g, asks, asks+1, asks)
		judge.Add(g, asks+1, asks, asks+1)
	}
	asks := func(p int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(p)) }
	served := func(p int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(processes + p)) }
	var pairs, goals []*temporal.Formula
	for p := range processes {
		goals = append(goals, temporal.Implies(asks(p), served(p)))
		for q := range p {
			pairs = append(pairs, temporal.Implies(temporal.And(asks(p), asks(q)), temporal.Or(served(p), served(q))))
		}
	}
	return g, temporal.Implies(temporal.And(pairs...), temporal.And(goals...))
}

// orders says for the graph of parts that each process is served again and again if any two processes ask again and again. This is so if the states take turns.
func orders(processes int) *temporal.Formula {
	infinitely := func(c int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(c)) }
	turns := temporal.And(infinitely(processes), temporal.Infinitely(temporal.Not(temporal.Cond(processes))))
	return temporal.Implies(turns, forAll(processes*processes*processes, func(i int) *temporal.Formula {
		p, q, r := i%processes, i/processes%processes, i/processes/processes
		if p >= q {
			return temporal.True
		}
		return temporal.Implies(temporal.And(infinitely(p), infinitely(q)), infinitely(processes+r))
	}))
}

// TestStop stops the search and the checkers at each time that they ask.
func TestStop(t *testing.T) {
	t.Parallel()
	large, kinds := largeGraph(5000), manyKinds(1<<15)
	neverComeBack := forAll(2, func(i int) *temporal.Formula {
		return temporal.Or(temporal.Always(temporal.Cond(i)), temporal.Infinitely(temporal.Cond(2)))
	})
	enough := errors.New("enough")
	for _, c := range []struct {
		g *temporal.Graph
		f *temporal.Formula
	}{
		{large, temporal.Implies(temporal.StrongFair(temporal.Cond(1), temporal.Cond(2)), temporal.LeadsTo(temporal.Cond(3), temporal.Cond(2)))},
		{large, temporal.Implies(temporal.Infinitely(temporal.Cond(1)), temporal.Infinitely(temporal.Or(temporal.Cond(1), temporal.Cond(2))))},
		{large, temporal.Implies(neverComeBack, temporal.Infinitely(temporal.Cond(3)))},
		// Most of the work is about the kinds of steps, before there are any nodes.
		{kinds, temporal.Always(temporal.Not(temporal.Cond(20)))},
	} {
		g, f := c.g, c.f
		asked := 0
		if _, err := Decide(g, f, func(int) error { asked++; return nil }); err != nil {
			t.Fatal(err)
		}
		if asked < 3 {
			t.Errorf("it asks only %d times", asked)
		}
		for at := range asked {
			n := 0
			loop, err := Decide(g, f, func(int) error {
				if n++; n > at {
					return enough
				}
				return nil
			})
			if err != enough || loop != nil {
				t.Errorf("stopped at time %d of %d: %v, %v", at, asked, loop, err)
			}
		}
	}
}

// TestAsksOften shows that no part of the work goes on for long without a question whether to stop. The graph has one large component, or only small ones.
func TestAsksOften(t *testing.T) {
	t.Parallel()
	const states = 1 << 18
	line, ring, pairs := longGraphs(states)
	var served []*temporal.Formula
	for i := range 8 {
		served = append(served, temporal.LeadsTo(temporal.Cond(i%4), temporal.And(temporal.Cond(i/4), temporal.Cond((i+1)%4))))
	}
	var rules []*temporal.Formula
	for i := range 9 {
		rules = append(rules, temporal.Always(temporal.Or(temporal.Cond(i), temporal.Eventually(temporal.Cond(i+1)))))
	}
	var steady, long []*temporal.Formula
	for i := range 1000 {
		steady = append(steady, temporal.Or(temporal.Cond(2*i), temporal.Infinitely(temporal.Cond(2*i+1))))
		long = append(long, temporal.Eventually(temporal.Cond(i+2)))
	}
	rings := *ring
	rings.True = []temporal.Set{temporal.NewSet(2000), temporal.NewSet(2000), temporal.NewSet(2000)}
	rings.True[2].Add(1)
	longer := *line
	longer.True = []temporal.Set{temporal.NewSet(104)}
	fewParts, few := parts(1<<8, 14)
	// All processes ask in each of these.
	alike := &temporal.Graph{True: []temporal.Set{fewParts.True[len(fewParts.True)-2], fewParts.True[len(fewParts.True)-1]}}
	for s := uint32(0); s < 400; s += 2 {
		alike.Initial = append(alike.Initial, s)
		judge.Add(alike, 0, s+1, 0)
		judge.Add(alike, 1, s, 1)
	}
	const actions = 300
	allPossible := &temporal.Graph{}
	for i := range uint32(actions) {
		// All actions but the first ones are possible in one of these two states, and nothing takes one.
		set := temporal.NewSet(3 + 2*actions)
		set.Add(1)
		for a := i; a < actions; a++ {
			set.Add(3 + 2*int(a))
		}
		allPossible.True, allPossible.Initial = append(allPossible.True, set), append(allPossible.Initial, 2*i)
		judge.Add(allPossible, actions, 2*i+1, i)
		judge.Add(allPossible, actions, 2*i, actions)
	}
	allPossible.True = append(allPossible.True, temporal.NewSet(3+2*actions))
	strong := forAll(actions, func(i int) *temporal.Formula { return temporal.StrongFair(temporal.Cond(3+2*i), temporal.Cond(4+2*i)) })
	// Each of these contains the fairness of all actions, or that some action stops being possible. In disjoint, each one is about others.
	same := func(n int) *temporal.Formula {
		return forAll(n, func(i int) *temporal.Formula {
			return temporal.Implies(strong, temporal.Infinitely(temporal.Cond(4+2*i)))
		})
	}
	disjoint := forAll(10, func(i int) *temporal.Formula {
		return temporal.Or(forAll(30, func(j int) *temporal.Formula { return temporal.Not(temporal.Infinitely(temporal.Cond(3 + 2*(i+10*j)))) }), temporal.Infinitely(temporal.Cond(4+2*i)))
	})
	others := forAll(299, func(i int) *temporal.Formula {
		return temporal.Implies(temporal.Infinitely(temporal.Cond(4+2*i)), temporal.Eventually(temporal.Always(temporal.Cond(6+2*i))))
	})
	small := forAll(100, func(i int) *temporal.Formula { return temporal.StrongFair(temporal.Cond(3+2*i), temporal.Cond(4+2*i)) })
	// Here, one action is possible in each component.
	onePossible := &temporal.Graph{}
	for i := range actions + 1 {
		set := temporal.NewSet(3 + 2*actions)
		set.Add(1)
		if i < actions {
			set.Add(3 + 2*i)
		}
		onePossible.True = append(onePossible.True, set)
	}
	for i := range uint32(1 << 14) {
		onePossible.Initial = append(onePossible.Initial, 2*i)
		judge.Add(onePossible, actions, 2*i+1, i%actions)
		judge.Add(onePossible, actions, 2*i, actions)
	}
	still := manyInitial(temporal.Chunk)
	still.True = []temporal.Set{temporal.NewSet(2000)}
	// Beside the states of still, many conditions come and go in two others.
	moving := manyInitial(temporal.Chunk)
	moving.True = []temporal.Set{temporal.NewSet(2000), temporal.NewSet(2000)}
	for i := range 1000 {
		moving.True[1].Add(i + 2)
	}
	moving.Initial = append(moving.Initial, temporal.Chunk)
	judge.Add(moving, 0, temporal.Chunk+1, 0)
	judge.Add(moving, 1, temporal.Chunk, 1)
	// Here, all of the first conditions are true again and again in each component, and all of the others but one. The last three tell the states of a component apart.
	const shared = 60
	brokenOnce := &temporal.Graph{}
	r := rand.New(rand.NewPCG(1, 2))
	for i := range uint32(60) {
		brokenOnce.Initial = append(brokenOnce.Initial, 3*i)
		for j := range uint32(3) {
			set := temporal.NewSet(2*shared + 3)
			set.Add(2*shared + int(j))
			brokenOnce.True = append(brokenOnce.True, set)
			judge.Add(brokenOnce, 3*i+j, 3*i+(j+1)%3, 3*i+j)
		}
		for c := range 2 * shared {
			if c != shared+int(i)%shared {
				brokenOnce.True[3*i+r.Uint32N(3)].Add(c)
			}
		}
	}
	some, never := temporal.Infinitely(temporal.Cond(1)), temporal.Infinitely(temporal.Cond(2))
	// Each of these is true from the start, and never changes.
	crashes := forAll(3, func(i int) *temporal.Formula {
		return temporal.Or(temporal.Always(temporal.Not(temporal.Cond(i+1))), never)
	})
	for _, c := range []struct {
		name string
		g    *temporal.Graph
		run  func(g *temporal.Graph, stop temporal.Stop) error
		want int
		// err is what it ends with.
		err error
	}{
		// The search goes in each node and out of it, and twice through the component. The checker goes through the nodes, and twice through the numbers.
		{"components of a line", line, decide(temporal.Not(some)), 384, nil},
		{"one component", ring, decide(temporal.Not(never)), 320, nil},
		// The way to the loop, the ways in it, and the values of the formulas.
		{"a loop", ring, decide(temporal.Not(some)), 387, nil},
		// "Avoid" goes through all of them once more.
		{"avoid", ring, decide(temporal.Implies(some, temporal.Infinitely(temporal.Or(temporal.Cond(1), temporal.Cond(2))))), 672, nil},
		{"nothing is unfair", ring, unfair(some), 320, nil},
		// The question whether this is so has a proof.
		{"the end is unfair", line, unfair(some), 672, nil},
		{"many components", pairs, decide(temporal.And(temporal.Implies(some, never), temporal.Implies(never, some))), 1327, nil},
		// The rest is about graphs and formulas in which other things than the number of states are large.
		{"many steps", manySteps(1000), decide(temporal.Always(temporal.Not(temporal.Cond(3)))), 494, nil},
		{"many steps and bits", manySteps(100), decide(temporal.Not(temporal.And(served...))), 696, nil},
		{"many initial states", manyInitial(1 << 18), decide(temporal.Always(temporal.Not(temporal.Cond(3)))), 480, nil},
		// Each problem has a condition for the first state, and it is false in all of them.
		{"many initial states that are no starts", manyInitial(1 << 18), decide(forAll(judge.Conditions-1, func(i int) *temporal.Formula {
			return temporal.Implies(temporal.Cond(0), temporal.Eventually(temporal.Cond(i+1)))
		})), 416, nil},
		{"many kinds", manyKinds(1 << 18), decide(temporal.Always(temporal.Not(temporal.Cond(20)))), 288, nil},
		{"many kinds and bits", manyKinds(1 << 10), decide(temporal.Not(temporal.And(rules...))), 126, nil},
		// goint looks at the graph for conditions that never come back, since a bit for each always would cost more.
		{"many conditions", line, decide(temporal.Implies(crashes, never)), 212, nil},
		// The search and the checker look at the graph once for all goals.
		{"many conditions for each goal", &longer, decide(forAll(50, func(i int) *temporal.Formula {
			return temporal.Implies(temporal.And(crashes, temporal.Or(temporal.Always(temporal.Cond(2*i+4)), temporal.Infinitely(temporal.Cond(2*i+5)))), never)
		})), 672, nil},
		{"many conditions and steps", manySteps(1000), decide(temporal.Implies(crashes, never)), 392, nil},
		{"many conditions and kinds", manyKinds(1 << 18), decide(temporal.Implies(crashes, never)), 216, nil},
		{"many problems", still, decide(temporal.Always(temporal.Or(steady...))), 5662, nil},
		{"large conditions", fewParts, decide(few), 929, nil},
		// goint looks only at the strongFair of an action to see whether a component can have this action again and again.
		{"many fair actions in each component", allPossible, decide(temporal.Implies(temporal.And(strong, some), never)), 213, nil},
		{"one fair action in each component", onePossible, decide(temporal.Implies(temporal.And(strong, some), never)), 4862, nil},
		// All large demands contain the same part, and the small ones are enough for most answers.
		{"demands with the same part", allPossible, decide(temporal.Implies(temporal.And(forAll(60, func(i int) *temporal.Formula {
			return temporal.Implies(strong, temporal.Infinitely(temporal.Cond(4+2*i)))
		}), strong, some), never)), 214, nil},
		// Only some of the demands are large. The others must not cost more because of them.
		{"small demands and large ones", allPossible, decide(temporal.Implies(temporal.And(forAll(15, func(i int) *temporal.Formula {
			return temporal.Or(temporal.Not(forAll(100, func(i int) *temporal.Formula { return temporal.StrongFair(temporal.Cond(3+2*i), temporal.Cond(4+2*i)) })), temporal.Infinitely(temporal.Cond(4+2*i)))
		}), strong, some), never)), 204, nil},
		// Here, no small demand decides anything first.
		{"only large demands with the same part", allPossible, decide(temporal.Implies(temporal.And(same(60), some), never)), 2857, nil},
		{"only large demands with other parts", allPossible, decide(temporal.Implies(temporal.And(disjoint, some), never)), 897, nil},
		{"large demands of both kinds", allPossible, decide(temporal.Implies(temporal.And(disjoint, same(30), some), never)), 956, nil},
		{"large demands of both kinds, and small ones", allPossible, decide(temporal.Implies(temporal.And(disjoint, same(30), small, some), never)), 884, nil},
		{"large demands with the same part, and small ones about others", allPossible, decide(temporal.Implies(temporal.And(same(60), others, some), never)), 5390, nil},
		{"large demands with other parts, and small ones about others", allPossible, decide(temporal.Implies(temporal.And(disjoint, others, some), never)), 1002, nil},
		// No demand alone rules anything out, and each mark of the shared part is in all of them. Then goint asks the whole condition, which has this part only once.
		{"demands with the same part in many different components", brokenOnce, decide(temporal.Implies(forAll(3, func(i int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(2*shared + i)) }), temporal.Not(forAll(shared, func(i int) *temporal.Formula {
			return temporal.Implies(forAll(shared, func(j int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(j)) }), temporal.Infinitely(temporal.Cond(shared+i)))
		})))), 12642, nil},
		{"an or with many parts", moving, decide(temporal.Not(temporal.And(temporal.Or(long[:200]...), forAll(1000, func(i int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(i)) })))), 475, nil},
		{"components with the same condition", alike, decide(orders(14)), 511, nil},
		{"components with other conditions", fewParts, decide(orders(14)), 3312, nil},
		{"a loop and many formulas", &rings, decide(temporal.Implies(some, temporal.Or(long...))), 2389, nil},
	} {
		asked := 0
		if err := c.run(c.g, func(bytes int) error {
			if bytes == 0 {
				asked++
			}
			return nil
		}); !errors.Is(err, c.err) {
			t.Errorf("%s: %v, want: %v", c.name, err, c.err)
		}
		t.Log(c.name, asked)
		if asked < c.want*19/20 || asked > c.want*21/20 {
			t.Errorf("%s: %d questions, want %d. If there is another amount of work now, change this number", c.name, asked, c.want)
		}
	}
}

// longGraphs returns three graphs with many states: a line, a ring, and pairs.
func longGraphs(states uint32) (line, ring, pairs *temporal.Graph) {
	line, ring = &temporal.Graph{Initial: []uint32{0}, True: judge.Kinds(judge.Conditions)}, &temporal.Graph{Initial: []uint32{0}, True: judge.Kinds(judge.Conditions)}
	for s := range states - 1 {
		judge.Add(line, 0, s+1, 0)
		judge.Add(ring, 0, s+1, 0)
	}
	judge.Add(line, 0)
	// The last step of the ring has condition 1.
	judge.Add(ring, 0, 0, 1<<1)

	// Two states follow each other in each component, and one of the steps has conditions 1 and 2.
	pairs = &temporal.Graph{True: judge.Kinds(judge.Conditions)}
	for s := uint32(0); s < states; s += 2 {
		pairs.Initial = append(pairs.Initial, s)
		judge.Add(pairs, 0, s+1, 0)
		judge.Add(pairs, 1<<1|1<<2, s, 0)
	}
	return line, ring, pairs
}

// fairUntilEnd is a line of states. A step can stay in each of them with condition 1, but not in the last one.
func fairUntilEnd(states uint32) *temporal.Graph {
	g := &temporal.Graph{Initial: []uint32{0}, True: judge.Kinds(judge.Conditions)}
	for s := range states - 1 {
		judge.Add(g, 1<<1, s+1, 0)
	}
	judge.Add(g, 0)
	return g
}

// blocks are some blocks of memory of the same size, allocated in the same place.
type blocks struct {
	at   string
	size int
}

// largeBlocks returns how many large blocks the program has allocated so far, if the runtime notes them. It needs a list, which is a large block by itself.
func largeBlocks(t *testing.T, records []runtime.MemProfileRecord) map[blocks]int {
	t.Helper()
	// What is there belongs to the last collection but one.
	for range 3 {
		runtime.GC()
	}
	n, ok := runtime.MemProfile(records, true)
	if !ok {
		t.Fatalf("there are %d places that allocate memory", n)
	}
	out := map[blocks]int{}
	for _, r := range records[:n] {
		if r.AllocObjects == 0 {
			continue
		}
		// All blocks in a record have the same size.
		size := int(r.AllocBytes / r.AllocObjects)
		if size < temporal.LargeBlock {
			continue
		}
		var at []string
		for frames := runtime.CallersFrames(r.Stack()); ; {
			f, more := frames.Next()
			if at = append(at, fmt.Sprintf("%s:%d", filepath.Base(f.File), f.Line)); !more || len(at) == 5 {
				break
			}
		}
		out[blocks{strings.Join(at, " "), size}] += int(r.AllocObjects)
	}
	return out
}

type roomCase struct {
	name string
	g    *temporal.Graph
	run  func(g *temporal.Graph, stop temporal.Stop) error
}

// roomCases need large blocks of memory in all places that can.
func roomCases() []roomCase {
	line, ring, pairs := longGraphs(1 << 18)
	_, long, _ := longGraphs(temporal.LargeBlock)
	some, never := temporal.Infinitely(temporal.Cond(1)), temporal.Infinitely(temporal.Cond(2))
	soon := temporal.LeadsTo(temporal.Cond(1), temporal.Cond(2))
	return []roomCase{
		{"line", line, decide(temporal.Not(some))},
		{"ring", ring, decide(temporal.Not(never))},
		{"loop", ring, decide(temporal.Not(some))},
		{"avoid", ring, decide(temporal.Implies(some, temporal.Infinitely(temporal.Or(temporal.Cond(1), temporal.Cond(2)))))},
		{"bits", ring, decide(temporal.Implies(soon, temporal.LeadsTo(temporal.Cond(0), temporal.Cond(2))))},
		{"nothing is unfair", ring, unfair(some)},
		{"everything is unfair", ring, unfair(never)},
		{"the end is unfair", line, unfair(some)},
		{"components", pairs, decide(temporal.And(temporal.Implies(some, never), temporal.Implies(never, some)))},
		{"loops in components", pairs, decide(temporal.Not(some))},
		{"a loop through many states", long, decide(temporal.Not(some))},
		{"many states until the end is unfair", fairUntilEnd(1 << 19), unfair(some)},
		{"many initial states", manyInitial(1 << 18), decide(temporal.Always(temporal.Not(temporal.Cond(3))))},
		{"many kinds", manyKinds(1 << 18), decide(temporal.Always(temporal.Not(temporal.Cond(20))))},
		{"many kinds that differ", manyKinds(1 << 18), decide(temporal.Implies(forAll(18, func(i int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(i)) }), temporal.Infinitely(temporal.Cond(20))))},
		{"conditions that never change", manyKinds(1 << 18), decide(temporal.Implies(forAll(18, func(i int) *temporal.Formula {
			return temporal.Or(temporal.Always(temporal.Cond(i)), temporal.Infinitely(temporal.Cond(20)))
		}), temporal.Always(temporal.Not(temporal.Cond(20)))))},
	}
}

// TestRoom checks that somebody asks for each large block of memory before allocating it.
func TestRoom(t *testing.T) {
	cases, records := roomCases(), make([]runtime.MemProfileRecord, 10_000)
	defer func(rate int) { runtime.MemProfileRate = rate }(runtime.MemProfileRate)
	// With this rate, the runtime misses a large block once in ten million times.
	runtime.MemProfileRate = temporal.LargeBlock / 16
	for _, c := range cases {
		questions, asked, before := 0, 0, largeBlocks(t, records)
		if err := c.run(c.g, func(bytes int) error {
			if bytes > 0 {
				questions, asked = questions+1, asked+bytes
			}
			return nil
		}); err != nil {
			t.Errorf("%s: %v", c.name, err)
		}
		got := largeBlocks(t, records)
		count, sum := 0, 0
		for b := range got {
			got[b] -= before[b]
			count, sum = count+got[b], sum+got[b]*b.size
		}
		maps.DeleteFunc(got, func(_ blocks, count int) bool { return count == 0 })
		// Go rounds up the sizes.
		if count == 0 || count > questions || sum > asked+asked/10 {
			t.Errorf("%s: goint asked for %d blocks and %d bytes, and not for all of these: %v", c.name, questions, asked, got)
		}
	}
}

// TestNoRoom checks that nothing goes on after somebody got no room for a large block.
func TestNoRoom(t *testing.T) {
	t.Parallel()
	for _, c := range roomCases() {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			// run refuses the question with this number.
			run := func(refuse int) (questions int, err error) {
				err = c.run(c.g, func(bytes int) error {
					if bytes > 0 {
						if questions++; questions == refuse {
							return errNoRoom
						}
					}
					return nil
				})
				return questions, err
			}
			all, err := run(0)
			if err != nil || all == 0 {
				t.Errorf("%d questions, %v", all, err)
			}
			for n := 1; n <= all; n++ {
				if asked, err := run(n); !errors.Is(err, errNoRoom) || asked != n {
					t.Errorf("%v after question %d of %d, and %d questions, want: %v", err, n, all, asked, errNoRoom)
				}
			}
		})
	}
}

var errNoRoom = errors.New("there is no room")

// TestList compares a list with a slice.
func TestList(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	var l list[int]
	var want []int
	for i := range 20 {
		for range r.IntN(3 * inBlock) {
			// It gets longer in one half of the rounds, and shorter in the other one.
			if more := r.IntN(4) > 0; more == (i%2 == 0) {
				l.add(len(want) * i)
				want = append(want, len(want)*i)
			} else if len(want) > 0 {
				l.drop()
				want = want[:len(want)-1]
			}
			if n := len(want); l.len() != n || n > 0 && *l.at(n - 1) != want[n-1] {
				t.Fatalf("%d elements, want %d", l.len(), n)
			}
		}
		for j, x := range want {
			if *l.at(j) != x {
				t.Fatalf("element %d is %d, want %d", j, *l.at(j), x)
			}
		}
	}
}

// manySteps is a graph with a step from each state to each other one.
func manySteps(states int) *temporal.Graph {
	s := &judge.Steps{Initial: []uint32{0}}
	for range states {
		s.Kinds = append(s.Kinds, make([]int, states))
	}
	return s.Graph()
}

// manyInitial is a graph with only initial states, and no step between them.
func manyInitial(states int) *temporal.Graph {
	g := &temporal.Graph{True: judge.Kinds(judge.Conditions)}
	for s := range uint32(states) {
		g.Initial = append(g.Initial, s)
		judge.Add(g, 0)
	}
	return g
}

// manyKinds is a graph with a few states, and with kinds that no step has.
func manyKinds(kinds int) *temporal.Graph {
	g := manyInitial(temporal.Chunk)
	g.True = nil
	for i := range kinds {
		// The conditions are the bits of the number.
		g.True = append(g.True, temporal.Set{uint64(i)})
	}
	return g
}

func decide(f *temporal.Formula) func(g *temporal.Graph, stop temporal.Stop) error {
	return func(g *temporal.Graph, stop temporal.Stop) error {
		_, err := Decide(g, f, stop)
		return err
	}
}

func unfair(f *temporal.Formula) func(g *temporal.Graph, stop temporal.Stop) error {
	return func(g *temporal.Graph, stop temporal.Stop) error {
		_, err := Unfair(g, f, stop)
		return err
	}
}

// wide returns a graph and a formula with the same answer, but with more marks: some of the new ones must occur infinitely often, some must not, and some are in an "or". So the marks of the formula come to any place in a word, or into several ones.
func wide(c judge.Choices, s *judge.Steps, f *temporal.Formula, more int) (*temporal.Graph, *temporal.Formula) {
	g := s.Graph()
	conditions := judge.Conditions
	// always returns a new condition that has the same value everywhere.
	always := func(value bool) *temporal.Formula {
		for i, set := range g.True {
			if conditions%64 == 0 {
				set = append(set, 0)
				g.True[i] = set
			}
			if value {
				set.Add(conditions)
			}
		}
		conditions++
		return temporal.Cond(conditions - 1)
	}
	var fair []*temporal.Formula
	for len(fair) < more {
		switch c.IntN(5) {
		case 0:
			fair = append(fair, temporal.Eventually(temporal.Always(always(true))))
		case 1:
			fair = append(fair, temporal.StrongFair(always(false), always(false)))
		case 2:
			fair = append(fair, temporal.StrongFair(temporal.Cond(c.IntN(judge.Conditions)), always(true)))
		default:
			fair = append(fair, temporal.Infinitely(always(true)))
		}
	}
	at := c.IntN(more + 1)
	return g, temporal.Implies(temporal.And(fair[:at]...), temporal.Implies(temporal.And(fair[at:]...), f))
}

// TestWide has the same random problems as other tests, but with many marks. The answer must stay the same, and wrong proofs must stay wrong.
func TestWide(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(11, 1))
	count := map[string]int{}
	for range 6000 {
		s, f := small(r)
		if r.IntN(2) == 0 {
			var fair []*temporal.Formula
			for range 2 + r.IntN(4) {
				fair = append(fair, temporal.StrongFair(temporal.Cond(r.IntN(judge.Conditions)), temporal.Cond(r.IntN(judge.Conditions))))
			}
			f = temporal.Implies(temporal.And(fair...), judge.RandomOften(r, 1+r.IntN(3)))
		}
		want, _, err := find(s.Graph(), f)
		if err != nil {
			continue
		}
		g, more := wide(r, s, f, []int{40, 60, 64, 125}[r.IntN(4)]+r.IntN(5))
		loop, proof, err := find(g, more)
		if err != nil {
			t.Fatalf("%v on %v: %v", more, *s, err)
		}
		if (loop != nil) != (want != nil) {
			t.Fatalf("%v on %v: found %v with many marks, and %v without them", more, *s, loop, want)
		}
		if loop != nil {
			count["false"]++
			if err := loop.Check(g, more, never); err != nil {
				t.Fatalf("%v on %v: %v: %v", more, *s, loop, err)
			}
			continue
		}
		count["true"]++
		if err := check(g, more, proof); err != nil {
			t.Fatalf("%v on %v: the checker does not accept the proof: %v", more, *s, err)
		}
		for _, rule := range rules(proof) {
			count[rule]++
		}
		// The proof must not be one for a graph in which the property is false.
		other := &judge.Steps{Initial: s.Initial}
		for _, row := range s.Kinds {
			other.Kinds = append(other.Kinds, slices.Clone(row))
		}
		from := r.IntN(len(s.Kinds))
		other.Kinds[from][r.IntN(len(s.Kinds))] = r.IntN(1<<(judge.Conditions-1))<<1 | s.Kinds[from][from]&1
		if bad, ok := judge.Exact(other.Graph(), f); ok && bad {
			count["wrong"]++
			changed := other.Graph()
			changed.True = g.True
			if check(changed, more, proof) == nil {
				t.Fatalf("%v on %v: the checker accepts a proof, but it is false", more, *other)
			}
		}
	}
	t.Log(count)
	for _, c := range []string{"false", "true", "paths", "avoid", "choose", "wrong"} {
		if count[c] < 15 {
			t.Errorf("only %d of the formulas are %s", count[c], c)
		}
	}
}

// TestTurn compares turn with its definition.
func TestTurn(t *testing.T) {
	r := rand.New(rand.NewPCG(12, 1))
	var a block
	for i := range a {
		a[i] = r.Uint64()
	}
	b := a
	b.turn()
	for i := range a {
		for j := range a {
			if a[i]>>j&1 != b[j]>>i&1 {
				t.Fatalf("bit %d of word %d is not at its place", j, i)
			}
		}
	}
}

// TestMarks has numbers of marks around the ends of a word, and many more.
func TestMarks(t *testing.T) {
	for _, n := range []int{1, 63, 64, 65, 127, 128, 129, 2000} {
		// The loop goes through n+1 states, and step i has mark i. The last one has none, and only it has the last condition.
		g := &temporal.Graph{Initial: []uint32{0}}
		var often []*temporal.Formula
		for i := range n + 1 {
			set := temporal.NewSet(n + 1)
			set.Add(i)
			g.True = append(g.True, set)
			often = append(often, temporal.Infinitely(temporal.Cond(i)))
			judge.Add(g, uint32(n), uint32((i+1)%(n+1)), uint32(i))
		}
		all, last := temporal.And(often[:n]...), often[n]
		if loop, err := Decide(g, temporal.Implies(all, last), never); loop != nil || err != nil {
			t.Errorf("%d marks: %v, %v, want a proof", n, loop, err)
		}
		if loop, err := Decide(g, temporal.Not(all), never); loop == nil || err != nil || len(loop.States) != n+1 {
			t.Errorf("%d marks: %v, want a loop through all states", n, err)
		}
		// If all but the last mark must occur, the loop must take the step with that one, too. So this is false for no behavior.
		if n > 1 {
			if loop, err := Decide(g, temporal.Implies(temporal.And(often[:n-1]...), often[n-1]), never); loop != nil || err != nil {
				t.Errorf("%d marks: %v, %v, want a proof", n, loop, err)
			}
		}
		if path, err := Unfair(g, all, never); path != nil || err != nil {
			t.Errorf("Unfair with %d marks: %v, %v", n, path, err)
		}
		// Nothing has a mark that a loop needs.
		g.True[n-1] = temporal.NewSet(n + 1)
		if loop, err := Decide(g, temporal.Not(all), never); loop != nil || err != nil {
			t.Errorf("%d marks, one of them missing: %v, %v, want a proof", n, loop, err)
		}
		if path, err := Unfair(g, all, never); len(path) != 1 || err != nil {
			t.Errorf("Unfair with %d marks, one of them missing: %v, %v", n, path, err)
		}
	}
}

// TestNested has an "avoid" inside another one, and all marks that matter are after the first word.
func TestNested(t *testing.T) {
	const before = 64
	cond, infinitely := temporal.Cond, temporal.Infinitely
	kind := func(on ...int) temporal.Set {
		set := temporal.NewSet(before + 6)
		for i := range before {
			set.Add(i)
		}
		for _, i := range on {
			set.Add(before + i)
		}
		return set
	}
	can1, can2, takes2, goal, takes1 := cond(before), cond(before+1), cond(before+2), cond(before+3), cond(before+5)
	// The goal comes only with a step that can do 1 or 2. 1 never happens, so a fair behavior can take the step with can1 only for a time. After this, 2 does not happen any more, so it is the same with can2.
	g := &temporal.Graph{Initial: []uint32{0}, True: []temporal.Set{kind(), kind(0, 2, 3), kind(1, 3)}}
	judge.Add(g, 0, 1, 0, 2, 1)
	judge.Add(g, 0, 0, 0, 2, 0)
	judge.Add(g, 0, 0, 2, 1, 0)
	f := temporal.Not(temporal.And(
		forAll(before, func(i int) *temporal.Formula { return infinitely(cond(i)) }),
		temporal.Implies(infinitely(can1), infinitely(takes1)),
		temporal.Implies(infinitely(can2), infinitely(takes2)),
		infinitely(goal),
	))
	var proof []temporal.Rule
	enough := errors.New("enough")
	loop, err := temporal.Decide(g, f, never, func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
		return search(g, f, stop, func(s temporal.Step) error {
			if proof = append(proof, s.Rule); len(proof) > 10 {
				return enough
			}
			return prove(s)
		})
	})
	if loop != nil || err != nil || !slices.Equal(proof, []temporal.Rule{temporal.Paths, temporal.Avoid, temporal.Avoid}) {
		t.Errorf("%v, %v, %v", loop, err, proof)
	}
}

// TestNoStates has a graph without a state, and one without an initial one. Every property is true there.
func TestNoStates(t *testing.T) {
	one := judge.RandomSteps(new(judge.Bytes), 1, 0)
	one.Initial = nil
	for _, s := range []*judge.Steps{{}, one} {
		for _, f := range []*temporal.Formula{temporal.False, temporal.Eventually(temporal.Cond(1)), temporal.Infinitely(temporal.Cond(1))} {
			if loop, err := Decide(s.Graph(), f, never); loop != nil || err != nil {
				t.Errorf("%v: %v, %v", f, loop, err)
			}
		}
	}
	if path, err := Unfair((&judge.Steps{}).Graph(), temporal.Infinitely(temporal.Cond(1)), never); path != nil || err != nil {
		t.Errorf("%v, %v", path, err)
	}
}

// These are the conditions of mutex for each process.
const (
	waits = iota
	enters
	canEnter
	takesEnter
	takesLeave
	up
	each
)

// mutex is a model of n processes that wait for a single place, as many specs are: 0 is somewhere else, 1 waits, and 2 is there. If they can crash, 3 is one that has, and stays so.
func mutex(n int, crash bool) *temporal.Graph {
	g := &temporal.Graph{Initial: []uint32{0}}
	numbers, kinds := map[string]uint32{}, map[string]uint32{}
	var states [][]byte
	number := func(s []byte) uint32 {
		i, ok := numbers[string(s)]
		if !ok {
			i = uint32(len(states))
			numbers[string(s)], states = i, append(states, s)
		}
		return i
	}
	// kind is that of the steps from a state that take one of the conditions of actions, or -1.
	kind := func(s []byte, takes int) uint32 {
		set := temporal.NewSet(each * n)
		for p, at := range s {
			if at == 1 {
				set.Add(each*p + waits)
				if !slices.Contains(s, 2) {
					set.Add(each*p + canEnter)
				}
			} else if at == 2 {
				set.Add(each*p + enters)
			}
			if at != 3 {
				set.Add(each*p + up)
			}
		}
		if takes >= 0 {
			set.Add(takes)
		}
		k, ok := kinds[fmt.Sprint(set)]
		if !ok {
			k = uint32(len(g.True))
			kinds[fmt.Sprint(set)], g.True = k, append(g.True, set)
		}
		return k
	}
	number(make([]byte, n))
	for i := 0; i < len(states); i++ {
		s := states[i]
		var steps []uint32
		for p, at := range s {
			if at == 3 {
				continue
			}
			if crash {
				next := slices.Clone(s)
				next[p] = 3
				steps = append(steps, number(next), kind(s, -1))
			}
			takes := []int{-1, each*p + takesEnter, each*p + takesLeave}[at]
			if at == 1 && slices.Contains(s, 2) {
				continue
			}
			next := slices.Clone(s)
			next[p] = (at + 1) % 3
			steps = append(steps, number(next), kind(s, takes))
		}
		judge.Add(g, kind(s, -1), steps...)
	}
	return g
}

// TestShapes has the usual properties of n processes, written in different ways. The work must not grow with the number of ways to combine the processes.
func TestShapes(t *testing.T) {
	t.Parallel()
	for _, n := range []int{8, 9} {
		g := mutex(n, false)
		all := func(f func(p int) *temporal.Formula) *temporal.Formula {
			var fs []*temporal.Formula
			for p := range n {
				fs = append(fs, f(each*p))
			}
			return temporal.And(fs...)
		}
		not, and, or, implies, iff, inf := temporal.Not, temporal.And, temporal.Or, temporal.Implies, temporal.Iff, temporal.Infinitely
		cond := temporal.Cond
		waits := func(p int) *temporal.Formula { return inf(cond(p)) }
		enters := func(p int) *temporal.Formula { return inf(cond(p + 1)) }
		in := func(p int) *temporal.Formula { return implies(waits(p), enters(p)) }
		out := func(p int) *temporal.Formula {
			return implies(enters(p), inf(not(cond(p+1))))
		}
		var some []*temporal.Formula
		for p := range n {
			some = append(some, and(waits(each*p), not(enters(each*p))))
		}
		pairs := func(f func(p, q int) *temporal.Formula) *temporal.Formula {
			return all(func(p int) *temporal.Formula {
				return all(func(q int) *temporal.Formula {
					if p == q {
						return temporal.True
					}
					return f(p, q)
				})
			})
		}
		alone := pairs(func(p, q int) *temporal.Formula { return not(and(enters(p), enters(q))) })
		same := all(func(p int) *temporal.Formula { return iff(waits(p), enters(p)) })
		first := temporal.LeadsTo(cond(0), cond(1))
		// These are true for a process that never waits, or never gets in.
		idle := func(p, c int) *temporal.Formula { return temporal.Always(not(cond(p + c))) }
		for _, c := range []struct {
			name string
			want *temporal.Formula
		}{
			{"p gets in again and again if it waits again and again", all(in)},
			{"the same with not and and", all(func(p int) *temporal.Formula { return not(and(waits(p), not(enters(p)))) })},
			{"there is no p for which it is false", not(or(some...))},
			{"p gets in and out", all(func(p int) *temporal.Formula { return and(in(p), out(p)) })},
			{"the same with not and or", all(func(p int) *temporal.Formula { return not(not(not(or(not(in(p)), not(out(p)))))) })},
			{"all get in, and all get out", and(all(in), all(out))},
			{"entering is fair", all(func(p int) *temporal.Formula { return temporal.StrongFair(cond(p+canEnter), cond(p+takesEnter)) })},
			{"p waits again and again if and only if it gets in", same},
			{"the same, and it gets out", all(func(p int) *temporal.Formula { return and(iff(waits(p), enters(p)), out(p)) })},
			{"the first one gets in, if each waits again and again if and only if it gets in", implies(same, first)},
			{"p gets in after it waits", all(func(p int) *temporal.Formula { return temporal.LeadsTo(cond(p), cond(p+1)) })},
			{"p waits only for some time", all(func(p int) *temporal.Formula { return inf(or(not(cond(p)), cond(p+1))) })},
			{"all that wait get in, or all that get in wait", or(all(in), all(func(p int) *temporal.Formula { return implies(enters(p), waits(p)) }))},
			{"no two of them get in again and again", alone},
			{"p gets in again and again if q does", pairs(func(p, q int) *temporal.Formula { return implies(and(enters(q), waits(p)), enters(p)) })},
			{"the first one gets in if no two of them do again and again", implies(alone, first)},
			{"the first one gets in if at most one of them ever waits", implies(pairs(func(p, q int) *temporal.Formula { return or(idle(p, 0), idle(q, 0)) }), first)},
			{"no two of them get in again and again if no two of them wait", implies(pairs(func(p, q int) *temporal.Formula { return not(and(waits(p), waits(q))) }), alone)},
			{"the same with implies", implies(pairs(func(p, q int) *temporal.Formula { return implies(temporal.Eventually(cond(p)), idle(q, 0)) }), first)},
			{"the first one gets in if none ever does, unless the last one never waits", implies(all(func(p int) *temporal.Formula {
				return or(idle(each*(n-1), 0), idle(p, 1))
			}), first)},
			{"the same with the last one at the end", implies(all(func(p int) *temporal.Formula {
				return or(idle(p, 1), idle(each*(n-1), 0))
			}), first)},
		} {
			// With weak fairness, a process can wait forever. With strong fairness, it cannot.
			for _, strong := range []bool{false, true} {
				enter := temporal.WeakFair
				if strong {
					enter = temporal.StrongFair
				}
				fair := all(func(p int) *temporal.Formula {
					return and(enter(cond(p+canEnter), cond(p+takesEnter)), temporal.WeakFair(cond(p+1), cond(p+takesLeave)))
				})
				steps, orders := 0, 0
				f := implies(fair, c.want)
				loop, err := search(g, f, never, func(s temporal.Step) error {
					if steps++; s.Number != nil {
						orders++
					}
					return nil
				})
				if err != nil {
					t.Fatalf("%s: %v", c.name, err)
				}
				t.Logf("%d: %s, strong: %t, violated: %t, %d steps, %d of them with numbers", n, c.name, strong, loop != nil, steps, orders)
				if most := 5 * n * n; steps > most {
					t.Errorf("%s: %d steps", c.name, steps)
				}
				if _, err := Decide(g, f, never); err != nil {
					t.Errorf("%s: %v", c.name, err)
				}
			}
		}
	}
}

// TestCrashes has processes that are fair only as long as they do not crash. The graph has a part for each set of processes that have crashed. In each of them, the work must not grow with the number of ways to combine the assumptions.
func TestCrashes(t *testing.T) {
	t.Parallel()
	not, and, or, implies, cond := temporal.Not, temporal.And, temporal.Or, temporal.Implies, temporal.Cond
	const n = 7
	g := mutex(n, true)
	stays := func(p int) *temporal.Formula { return temporal.Always(cond(each*p + up)) }
	fair := func(p int) *temporal.Formula {
		return and(temporal.StrongFair(cond(each*p+canEnter), cond(each*p+takesEnter)), temporal.WeakFair(cond(each*p+enters), cond(each*p+takesLeave)))
	}
	served := func(p int) *temporal.Formula { return temporal.LeadsTo(cond(each*p+waits), cond(each*p+enters)) }
	fairIfUp := forAll(n, func(p int) *temporal.Formula { return implies(stays(p), fair(p)) })
	oneCrash := forAll(n, func(p int) *temporal.Formula {
		return forAll(p, func(q int) *temporal.Formula { return or(stays(p), stays(q)) })
	})
	for _, c := range []struct {
		name  string
		f     *temporal.Formula
		holds bool
	}{
		{"one gets in", implies(fairIfUp, implies(stays(0), served(0))), true},
		{"one gets in, or crashes", implies(fairIfUp, served(0)), false},
		{"one gets out", implies(fairIfUp, implies(stays(0), temporal.Infinitely(not(cond(enters))))), true},
		{"all get out", implies(fairIfUp, forAll(n, func(p int) *temporal.Formula {
			return implies(stays(p), temporal.Infinitely(not(cond(each*p+enters))))
		})), true},
		{"the same with eventually", implies(forAll(n, func(p int) *temporal.Formula {
			return or(temporal.Eventually(not(cond(each*p+up))), fair(p))
		}), temporal.LeadsTo(cond(enters), not(and(cond(enters), cond(up))))), true},
		{"one gets out, or has crashed", implies(fairIfUp, temporal.LeadsTo(cond(enters), or(not(cond(enters)), not(cond(up))))), true},
		{"at most one crashes, and one gets in", implies(and(oneCrash, forAll(n, fair)), served(0)), false},
		{"at most one crashes, and one of two gets out", implies(and(oneCrash, fairIfUp), temporal.Infinitely(not(and(cond(enters), cond(each+enters))))), true},
	} {
		steps := 0
		loop, err := temporal.Decide(g, c.f, never, func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
			return search(g, f, stop, func(s temporal.Step) error { steps++; return prove(s) })
		})
		if err != nil || (loop == nil) != c.holds {
			t.Errorf("%s: %v, %v", c.name, loop, err)
		}
		t.Logf("%s: %d steps", c.name, steps)
		if steps > n<<n {
			t.Errorf("%s: %d steps", c.name, steps)
		}
	}
}

// TestSame shows that the answer depends only on the states and steps: the same search gives the same behavior.
func TestSame(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(8, 1))
	for range 2000 {
		s, f := small(r)
		one, _, err := find(s.Graph(), f)
		if err != nil {
			continue
		}
		two, _, _ := find(s.Graph(), f)
		if fmt.Sprint(one) != fmt.Sprint(two) {
			t.Fatalf("%v on %v: %v and %v", f, *s, one, two)
		}
	}
}
