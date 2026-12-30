package search

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// tryWay decides a formula with only one way, and gives up after most questions to stop. work is how many it needed.
func tryWay(l limits, w way, g *temporal.Graph, f *temporal.Formula, most int) (answer string, work int) {
	loop, _, err := l.turn(w, g, f, func(int) error {
		if work++; work > most {
			return errEnough
		}
		return nil
	})
	switch {
	case errors.Is(err, errEnough):
		return "too much work", work
	case errors.Is(err, temporal.ErrTooLarge):
		return "too large", work
	case err != nil:
		return err.Error(), work
	case loop != nil:
		return "false", work
	}
	return "true", work
}

// slowRing has n processes that pass a token around, and one of them can crash for ever. The one that has the token is late after some ticks of a clock. The property says that the first one is not late again and again if nobody crashes. It assumes that at most one process crashes, and that each one that is late crashes. If all formulas are settled, they fall into one problem with a bit for each process, and the cases leave one small problem for each.
func slowRing(n, ticks int) (*temporal.Graph, *temporal.Formula) {
	g := &temporal.Graph{Initial: []uint32{0}}
	// down is n if all are up.
	state := func(token, down, clock int) uint32 { return uint32((token*(n+1)+(down+1)%(n+1))*ticks + clock) }
	for token := range n {
		for d := range n + 1 {
			for clock := range ticks {
				down := (d + n) % (n + 1)
				set := temporal.NewSet(2*n + 1)
				if clock == ticks-1 {
					set.Add(lateIn(token))
				}
				if down == n {
					set.Add(noCrash(n))
				} else {
					set.Add(crashIn(down))
				}
				kind := uint32(len(g.True))
				g.True = append(g.True, set)
				var steps []uint32
				if clock > 0 {
					steps = append(steps, state((token+1)%n, down, 0), kind)
				}
				if token != down {
					steps = append(steps, state(token, down, (clock+1)%ticks), kind)
				}
				if down == n {
					for p := range n {
						steps = append(steps, state(token, p, clock), kind)
					}
				}
				judge.Add(g, kind, steps...)
			}
		}
	}
	return g, temporal.Implies(temporal.And(oneOf(0, n), reacts(n)), notLate(n, 0))
}

// lateIn, crashIn and noCrash are the conditions of slowRing with n processes.
func lateIn(p int) int  { return 2 * p }
func crashIn(p int) int { return 2*p + 1 }
func noCrash(n int) int { return 2 * n }

// oneOf says that at most one of the processes from one to below another one crashes.
func oneOf(from, to int) *temporal.Formula {
	up := func(p int) *temporal.Formula { return temporal.Always(temporal.Not(temporal.Cond(crashIn(p)))) }
	return forAll(to-from, func(p int) *temporal.Formula {
		return forAll(p, func(q int) *temporal.Formula { return temporal.Or(up(from+p), up(from+q)) })
	})
}

// reacts says that each of the first processes crashes if it is late.
func reacts(some int) *temporal.Formula {
	return forAll(some, func(p int) *temporal.Formula {
		return temporal.LeadsTo(temporal.Cond(lateIn(p)), temporal.Cond(crashIn(p)))
	})
}

// notLate says that a process is not late again and again if none of all n crashes.
func notLate(n, p int) *temporal.Formula {
	return temporal.Implies(temporal.Infinitely(temporal.Cond(noCrash(n))), temporal.Eventually(temporal.Always(temporal.Not(temporal.Cond(lateIn(p))))))
}

// lostRing has n processes that pass a token around. The one that has it can crash for ever, and then it is late again and again. Another variable makes more states. The property is false. With settleLast, it is one problem with a bit for each process. With casesFirst, there is also a small one, and that has the violation.
func lostRing(n, values int) (*temporal.Graph, *temporal.Formula) {
	const what = 3
	token, down, late := func(p int) int { return what * p }, func(p int) int { return what*p + 1 }, func(p int) int { return what*p + 2 }
	g := &temporal.Graph{Initial: []uint32{0}}
	// crashed is 0 if all are up, and then p + 1.
	state := func(at, crashed, isLate, value int) uint32 {
		return uint32(((at*(n+1)+crashed)*2+isLate)*values + value%values)
	}
	for at := range n {
		for crashed := range n + 1 {
			for isLate := range 2 {
				for value := range values {
					set := temporal.NewSet(what * n)
					set.Add(token(at))
					if crashed > 0 {
						set.Add(down(crashed - 1))
						if isLate == 1 {
							set.Add(late(crashed - 1))
						}
					}
					kind := uint32(len(g.True))
					g.True = append(g.True, set)
					var steps []uint32
					if crashed != at+1 {
						steps = append(steps, state((at+1)%n, crashed, isLate, value+1), kind)
					}
					if crashed == 0 {
						steps = append(steps, state(at, at+1, 0, value+1), kind)
					} else {
						steps = append(steps, state(at, crashed, 1-isLate, value+1), kind)
					}
					judge.Add(g, kind, steps...)
				}
			}
		}
	}
	and, or, not, c := temporal.And, temporal.Or, temporal.Not, temporal.Cond
	up := func(p int) *temporal.Formula { return temporal.Always(not(c(down(p)))) }
	// again says that a process gets the token again and again, and p is down and late after that.
	again := func(at, p int) *temporal.Formula {
		return temporal.Infinitely(and(c(token(at%n)), temporal.Eventually(and(c(down(p)), c(late(p))))))
	}
	return g, temporal.Implies(and(
		or(forAll(n, up), forAll(n, func(p int) *temporal.Formula { return not(up(p)) })),
		forAll(n, func(p int) *temporal.Formula { return and(or(up(p), again(p, p)), or(up(p), again(p+1, p))) }),
	), not(temporal.Infinitely(c(token(0)))))
}

// manyGoals has four goals for which the search chooses the order with less work but more problems, and one that needs more than what is left of these.
func manyGoals() (*temporal.Graph, *temporal.Formula) {
	const n = 17
	assumptions, goals := steered()
	large := temporal.Implies(temporal.And(assumptions[1].of(n), assumptions[4].of(n), assumptions[0].of(n), assumptions[3].of(n)), goals[3].of(n))
	first := temporal.Implies(fewLarge(7, 8))
	return crashRing(n, false), temporal.And(forAll(4, func(k int) *temporal.Formula {
		return temporal.Implies(temporal.Infinitely(temporal.Cond(perProcess*(k+8)+holds)), first)
	}), large)
}

// TestAnswerOfOneOrder has properties for which only one order has an answer, and the search does not come to it by itself.
func TestAnswerOfOneOrder(t *testing.T) {
	t.Parallel()
	for _, c := range []struct {
		name   string
		of     func() (*temporal.Graph, *temporal.Formula)
		answer string
	}{
		{"a violation, and no proof is possible", func() (*temporal.Graph, *temporal.Formula) { return lostRing(17, 100) }, "false"},
		{"a violation, with more states", func() (*temporal.Graph, *temporal.Formula) { return lostRing(17, 300) }, "false"},
		{"too many problems together", manyGoals, "true"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			g, f := c.of()
			answers := map[string]int{}
			for _, o := range []order{settleLast, casesFirst} {
				a, _ := decideIn(g, f, o, 20_000)
				answers[a]++
			}
			if answers[c.answer] != 1 || answers["too large"] != 1 {
				t.Fatalf("with one order: %v, want %s once, and too large", answers, c.answer)
			}
			loop, err := Decide(g, f, never)
			if err != nil || (loop != nil) != (c.answer == "false") {
				t.Errorf("a violation: %v, error: %v, want %s", loop != nil, err, c.answer)
			}
		})
	}
}

// testRounds are short, so that small properties need several.
var testRounds = rounds{first: 8, second: 32, share: 2}

// most is the most work until there is an answer by Theorem 6, if one way alone has it after the given work.
func (r rounds) most(work int) int {
	growth := max(4, (r.second+r.first-1)/r.first)
	return 2 * len(ways) * max(r.first, growth*r.share*work)
}

// TestWays has the ways once more, so that none gets lost by mistake.
func TestWays(t *testing.T) {
	want := []way{{order: undecided}, {order: settleLast}, {order: casesFirst}, {order: settleLast, plain: true}, {order: casesFirst, plain: true}}
	if !slices.Equal(ways, want) {
		t.Errorf("%+v, want %+v", ways, want)
	}
}

// TestSlowWays checks that a way that takes very long is of no matter, wherever it is in the list.
func TestSlowWays(t *testing.T) {
	t.Parallel()
	g, f := slowRing(12, 20)
	least, slow := math.MaxInt, 0
	for _, w := range ways {
		if a, work := tryWay(usualLimits, w, g, f, 20_000); a == "true" {
			least = min(least, work)
		} else {
			slow++
		}
	}
	most := testRounds.most(least)
	// The first way is one of the slow ones.
	if a, _ := tryWay(usualLimits, ways[0], g, f, most); slow == 0 || a != "too much work" {
		t.Errorf("%d ways take long, and the first one says %q", slow, a)
	}
	proves := func(name string, r rounds, ways []way, most int) {
		work := 0
		loop, err := r.decide(usualLimits, ways, g, f, func(int) error {
			if work++; work > most {
				return errEnough
			}
			return nil
		}, atLimits)
		if loop != nil || err != nil {
			t.Errorf("%s: %v, %v after %d questions, want a proof, since one way needs only %d", name, loop, err, work, least)
		}
	}
	for i := range ways {
		proves(fmt.Sprintf("%+v first", ways[i]), testRounds, slices.Concat(ways[i:], ways[:i]), most)
	}
	// The usual first round is long enough for a small part of a way like this one, and short enough for the user.
	proves("usual rounds", usualRounds, ways, 2*usualRounds.first)
}

// TestRounds writes down the work of each turn. The one of the first way counts together with that of the next one, since it only pauses.
func TestRounds(t *testing.T) {
	t.Parallel()
	settled, cases := way{order: settleLast, plain: true}, way{order: casesFirst, plain: true}
	// Only the plain ways can answer this, and the others end at once.
	low, g, f := limits{problems: 50, free: 6, table: usualLimits.table}, ring(300), skippedCase()
	r := rounds{first: 2, second: 16, share: 2}
	for _, c := range []struct {
		name string
		ways []way
		want []int
	}{
		// The third one would do the same as the first one, so it has no turn.
		{"the first one is out", []way{{order: undecided}, settled, {order: settleLast}, cases}, []int{0, 2 + 1, 14 + 8, 48 + 32}},
		// The last one would also not end in these rounds.
		{"the first one stays", []way{settled, {order: undecided}, cases, cases}, []int{2 + 0, 1, 14 + 8, 48 + 32}},
	} {
		var got []int
		asked := 0
		_, err := r.decide(low, c.ways, g, f, func(int) error { asked++; return nil }, func(error, bool) bool {
			got, asked = append(got, asked), 0
			return len(got) < len(c.want)
		})
		if !slices.Equal(got, c.want) || !isTooLarge(err) {
			t.Errorf("%s: %v, %v, want %v", c.name, got, err, c.want)
		}
	}
	// Nobody waits for the last one.
	turns := 0
	if loop, err := r.decide(low, []way{{order: undecided}, settled}, g, f, never, func(error, bool) bool { turns++; return true }); loop == nil || err != nil || turns != 1 {
		t.Errorf("the last one: %v, %v, and %d turns before it, want a violation after 1", loop, err, turns)
	}
	// A large block is work, too, for the first way as well as for the others.
	if err := inRound(never, 100)(1 << 30); err != errRound {
		t.Errorf("a large block: %v", err)
	}
	asked, cost, paused := 0, 0, false
	g, f = ring(1000), skippedCase()
	count := func(bytes int) error {
		asked++
		cost += costOf(bytes)
		paused = paused || active() > 1
		return nil
	}
	if _, _, err := usualLimits.turn(settled, g, f, count); err != nil || cost < asked+100 {
		t.Fatalf("%v, with %d questions for a cost of %d", err, asked, cost)
	}
	if _, err := (rounds{first: (asked + cost) / 2, second: 1 << 20, share: 1}).decide(usualLimits, []way{settled, cases}, g, f, count, atLimits); err != nil || !paused {
		t.Errorf("the first way with large blocks: %v, and it pauses: %v", err, paused)
	}
}

// TestFirstLimit checks that the error is that of the way that came to a limit first, also if another one is the first in the list, and if there was not enough memory for both at once.
func TestFirstLimit(t *testing.T) {
	t.Parallel()
	g, _ := lostRing(17, 100)
	f := twoCases(16, 3)
	first, second := way{order: undecided}, way{order: casesFirst, plain: true}
	alone := func(w way) (string, int) {
		work := 0
		_, _, err := usualLimits.turn(w, g, f, func(int) error { work++; return nil })
		return fmt.Sprint(err), work
	}
	long, more := alone(first)
	short, less := alone(second)
	// The second one is out in the third round, and the first one has only had 128 by then.
	if long == short || less > 64 || more <= 128 {
		t.Fatalf("%q after %d questions, and %q after %d", long, more, short, less)
	}
	full := errors.New("full")
	for _, most := range []int{1, 2} {
		limits := 0
		_, err := testRounds.decide(usualLimits, []way{first, second}, g, f, func(int) error {
			if active() > most {
				limits++
				return full
			}
			return nil
		}, func(err error, _ bool) bool { return err == full || isTooLarge(err) })
		if fmt.Sprint(err) != short || limits != 2-most {
			t.Errorf("memory for %d: %v after %d limits, want %s", most, err, limits, short)
		}
	}
}

// active counts the searches that called stop, one in a pause of the other.
func active() (n int) {
	pc := make([]uintptr, 200)
	frames := runtime.CallersFrames(pc[:runtime.Callers(1, pc)])
	for {
		at, more := frames.Next()
		if strings.HasSuffix(at.Function, "limits.search") {
			n++
		}
		if !more {
			return n
		}
	}
}

// TestMemoryInAPause does not have enough memory for two ways at once. This must take out none of them, wherever the only one with an answer is.
func TestMemoryInAPause(t *testing.T) {
	t.Parallel()
	g, f := slowRing(12, 20)
	slow, fast, least := ways[0], way{}, math.MaxInt
	for _, w := range ways {
		if a, work := tryWay(usualLimits, w, g, f, 5000); a == "true" && work < least {
			fast, least = w, work
		}
	}
	// There are at most three ways in this test, and each of them needs at most this in a round with enough work.
	enough := 2 * 3 * 4 * testRounds.share * least
	if a, _ := tryWay(usualLimits, slow, g, f, enough); a != "too much work" {
		t.Fatalf("the first way says %q", a)
	}
	full := errors.New("full")
	for _, ways := range [][]way{{slow, fast}, {fast, slow}, {slow, slow, fast}} {
		asked, limits := 0, 0
		loop, err := testRounds.decide(usualLimits, ways, g, f, func(int) error {
			if asked++; asked > 2*enough {
				return errEnough
			}
			if active() > 1 {
				return full
			}
			return nil
		}, func(err error, out bool) bool {
			if err == full {
				limits++
			}
			if out {
				t.Errorf("%+v: a way is out: %v", ways, err)
			}
			return err == full || isTooLarge(err)
		})
		if loop != nil || err != nil || limits != 1 {
			t.Errorf("%+v: %v, %v after %d questions and %d limits, want a proof after one limit", ways, loop, err, asked, limits)
		}
	}
	// The limit comes in the third round, in which the first way has 128. This one begins again, and not another one. If it was no limit, the search ends.
	for _, goesOn := range []bool{true, false} {
		cost, inPause := 0, false
		_, err := testRounds.decide(usualLimits, []way{slow, fast}, g, f, func(bytes int) error {
			if cost > 60 && active() > 1 {
				return full
			}
			cost += costOf(bytes)
			return nil
		}, func(err error, _ bool) bool {
			if err == full {
				inPause, cost = true, 0
				return goesOn
			}
			return !inPause
		})
		switch {
		case !inPause:
			t.Error("there is no limit in a pause")
		case goesOn && (!isTooLarge(err) || cost <= 32 || cost > 128):
			t.Errorf("%v after %d more, want the end of the round of 128", err, cost)
		case !goesOn && (err != full || cost != 0):
			t.Errorf("%v after %d more, want the error of the pause", err, cost)
		}
	}
}

// TestCountIsTheSame checks that the work does not depend on the order of a map. Otherwise, a turn could end at another place in each run, and goint could show another behavior.
func TestCountIsTheSame(t *testing.T) {
	t.Parallel()
	const words = 60
	set := temporal.NewSet(64 * words)
	g := &temporal.Graph{Initial: []uint32{0}, True: []temporal.Set{set}}
	judge.Add(g, 0, 0, 0)
	// The words have different numbers of conditions.
	f := forAll(words, func(i int) *temporal.Formula {
		return forAll(1+i, func(k int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(64*i + k)) })
	})
	first := 0
	for range 5 {
		asked := 0
		s := newSearcher(g, func(int) error { asked++; return nil })
		n, err := s.nodes(s.layout(s.problem(want{s.of(f), true})))
		if err != nil {
			t.Fatal(err)
		}
		e := n.evaluator(n.often)
		for range 20_000 {
			if err := e.load(0); err != nil {
				t.Fatal(err)
			}
		}
		if first == 0 {
			first = asked
		}
		if asked != first || asked < 1000 {
			t.Errorf("%d questions, and %d the first time", asked, first)
		}
	}
}

// low are limits that many of someProperty come to.
var low = limits{problems: 60, free: 5, table: 6000}

// someProperty returns a random property, and a model for it.
func someProperty(i int) (*temporal.Graph, *temporal.Formula) {
	assumptions, goals := steered()
	r := rand.New(rand.NewPCG(5, uint64(i)))
	n := 4 + r.IntN(4)
	of := func(from []about, count int) *temporal.Formula {
		return forAll(count, func(int) *temporal.Formula { return from[r.IntN(len(from))].of(n) })
	}
	f := forAll(1+r.IntN(4), func(int) *temporal.Formula {
		if n > 4 && r.IntN(3) == 0 {
			some := 3 + r.IntN(n-4)
			return temporal.Implies(fewLarge(some, 1+r.IntN(some)))
		}
		return temporal.Implies(of(assumptions, 1+r.IntN(3)), of(goals, 1))
	})
	return crashRing(n, r.IntN(2) == 0), f
}

// eachProperty calls check with some of someProperty, several at the same time.
func eachProperty(count int, check func(i int, g *temporal.Graph, f *temporal.Formula)) {
	var wg sync.WaitGroup
	free := make(chan struct{}, runtime.GOMAXPROCS(0))
	for i := range count {
		free <- struct{}{}
		wg.Go(func() {
			defer func() { <-free }()
			g, f := someProperty(i)
			check(i, g, f)
		})
	}
	wg.Wait()
}

// TestLeanCovers compares way.covers with the function in proofs/Goint/Covers.lean, for which Lean has checked Theorem 7 of docs/temporal.md. proofs/README.md says how to run it.
func TestLeanCovers(t *testing.T) {
	program := os.Getenv("GOINT_LEAN")
	if program == "" {
		t.Skip("GOINT_LEAN does not have the path of the program in Lean")
	}
	bools := []bool{false, true}
	var all []way
	for _, o := range []order{undecided, settleLast, casesFirst} {
		for _, plain := range bools {
			all = append(all, way{o, plain})
		}
	}
	run := exec.Command(program)
	run.Stdin = strings.NewReader("covers\n")
	out, err := run.CombinedOutput()
	if err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	theirs := strings.TrimSpace(string(out))
	if want := len(all) * 8 * len(all); len(theirs) != want {
		t.Fatalf("Lean has not %d answers: %s", want, theirs)
	}
	for _, w := range all {
		for i := range 8 {
			m := mattered{order: i&4 != 0, plain: i&2 != 0, looked: i&1 != 0}
			for _, other := range all {
				if ours := w.covers(m, other); ours != (theirs[0] == '1') {
					t.Errorf("%+v covers %+v after %+v: goint says %t, and Lean does not", w, other, m, ours)
				}
				theirs = theirs[1:]
			}
		}
	}
}

// TestCovers checks Theorem 7 of docs/temporal.md for the search itself: if a turn says that another way would do the same, it does. Lean cannot know whether the search notes all that matters.
func TestCovers(t *testing.T) {
	t.Parallel()
	const enough = 300
	var mu sync.Mutex
	// same has how many pairs did the same, and other how many did something else.
	same, other := map[string]int{}, map[string]int{}
	eachProperty(3000, func(i int, g *temporal.Graph, f *temporal.Formula) {
		type turn struct {
			ended
			// steps are those of the proof, and all has everything that somebody can see of the search.
			end, steps, all string
			violated        bool
		}
		// With fewer bits, it also matters more often whether a way is plain.
		l := low
		if i%2 == 0 {
			l = limits{problems: 60, free: 3, table: 2000}
			if i%4 == 0 {
				f = temporal.And(twoCases(3+i%3, 5+i%4), f)
			}
		}
		turns := make([]turn, len(ways))
		for k, w := range ways {
			d, work := &turns[k], 0
			d.way = w
			steps, asked := sha256.New(), sha256.New()
			loop, m, err := l.search(w, g, f, func(bytes int) error {
				fmt.Fprintln(asked, bytes)
				if work++; work > enough {
					return errEnough
				}
				return nil
			}, func(s temporal.Step) error {
				// Everything counts, also what a step gets later. Inside of another value, a pointer would only be an address.
				nodes := s.Nodes
				s.Nodes = nil
				fmt.Fprintf(steps, "%+v %+v\n", s, nodes)
				return nil
			})
			d.mattered = m
			d.end, d.violated = fmt.Sprint(loop, err), loop != nil
			d.steps = fmt.Sprintf("%s %x", d.end, steps.Sum(nil))
			d.all = fmt.Sprintf("%s %x", d.steps, asked.Sum(nil))
		}
		mu.Lock()
		defer mu.Unlock()
		for _, a := range turns {
			for _, b := range turns {
				if a.way == b.way {
					continue
				}
				pair := fmt.Sprintf("%+v and %+v", a.way, b.way)
				equal := a.all == b.all
				if a.way.order == undecided {
					// The quick look can have found the violation. It also asks, so nothing says how far the search came.
					if a.violated || strings.HasSuffix(a.end, errEnough.Error()) || strings.HasSuffix(b.end, errEnough.Error()) {
						continue
					}
					equal = a.steps == b.steps
				}
				if !equal {
					other[pair]++
				}
				if !a.way.covers(a.mattered, b.way) {
					continue
				}
				if same[pair]++; !equal {
					t.Errorf("property %d, %s: the first one covers the other one, but they differ: %s, %s", i, pair, a.end, b.end)
				}
			}
		}
	})
	for _, a := range ways {
		for _, b := range ways[1:] {
			if pair := fmt.Sprintf("%+v and %+v", a, b); a != b && (same[pair] < 50 || other[pair] < 50) {
				t.Errorf("not enough of these for %s: %d the same, %d not", pair, same[pair], other[pair])
			}
		}
	}
}

// TestQuickLeavesSomething has a property for which the first way does something else than all others, although their settings do not matter: its quick look has already found out what the graph makes sure about the conditions.
func TestQuickLeavesSomething(t *testing.T) {
	t.Parallel()
	// Condition 3 comes and goes, and the others are never true.
	g := &temporal.Graph{Initial: []uint32{0}, True: judge.Kinds(4)}
	judge.Add(g, 8, 1, 8)
	judge.Add(g, 0, 0, 0)
	always := func(c int) *temporal.Formula { return temporal.Always(temporal.Cond(c)) }
	// The search tries both values of often. With the first one, there is one bit, and that alone is no reason to look at the graph. With the other one, there are cases, and they are.
	often := temporal.Infinitely(temporal.Cond(3))
	f := temporal.Not(temporal.Eventually(temporal.And(temporal.Or(often, always(1), always(2)), temporal.Or(temporal.Not(often), temporal.Cond(0)))))
	run := func(w way) (m mattered, rules []temporal.Rule) {
		loop, m, err := usualLimits.search(w, g, f, never, func(s temporal.Step) error { rules = append(rules, s.Rule); return nil })
		if loop != nil || err != nil {
			t.Fatal(loop, err)
		}
		return m, rules
	}
	m, first := run(ways[0])
	_, second := run(ways[1])
	if slices.Equal(first, second) || m.order || m.plain {
		t.Fatalf("the first two ways: %v, %v, and %+v", first, second, m)
	}
	for _, w := range ways[1:] {
		if ways[0].covers(m, w) {
			t.Errorf("the first way covers %+v", w)
		}
	}
}

// TestOutWithoutATurn counts the turns for a property that is too large for all ways in the same way. If the first one ends at a limit of stop, this says nothing about the others, whatever its error is.
func TestOutWithoutATurn(t *testing.T) {
	t.Parallel()
	g, f := ring(8), twoCases(1, 1)
	for _, c := range []struct {
		name  string
		l     limits
		stop  temporal.Stop
		turns int
	}{
		{"a limit of the search", limits{problems: 0, free: 16, table: usualLimits.table}, never, 1},
		{"a limit of stop", usualLimits, func(int) error { return fmt.Errorf("%w for the memory", temporal.ErrTooLarge) }, len(ways)},
	} {
		turns := 0
		loop, err := usualRounds.decide(c.l, ways, g, f, c.stop, func(err error, out bool) bool { turns++; return isTooLarge(err) && out })
		if loop != nil || !isTooLarge(err) || turns != c.turns {
			t.Errorf("%s: %v, %v after %d turns, want %d", c.name, loop, err, turns, c.turns)
		}
	}
}

// TestShortAfterQuick has properties for which the quick look of a way that is undecided takes too much work for a round. Another one would do the same without it, and must get its turn.
func TestShortAfterQuick(t *testing.T) {
	t.Parallel()
	found := 0
	for i := range 1500 {
		g, f := someProperty(i)
		undecided, settled := ways[0], ways[1]
		more := 0
		loop, m, err := low.turn(undecided, g, f, func(int) error {
			if more++; more > 300 {
				return errEnough
			}
			return nil
		})
		if loop != nil || err != nil || !undecided.covers(m, settled) {
			continue
		}
		_, least := tryWay(low, settled, g, f, more)
		if more <= least {
			continue
		}
		found++
		ts := turns{rounds: rounds{share: 1}, limits: low, graph: g, formula: f, stop: never, again: atLimits, ways: []way{settled, undecided, settled}}
		if ts.others(least); !ts.done || ts.loop != nil || ts.err != nil {
			t.Errorf("property %d: no proof with a work of %d after a turn that needs %d", i, least, more)
		}
	}
	if found < 3 {
		t.Errorf("only %d of these", found)
	}
}

// TestAnswerOfOneWay checks Theorem 6 of docs/temporal.md with small limits: there is an answer whenever one of the ways alone has one, and it does not take too much work.
func TestAnswerOfOneWay(t *testing.T) {
	t.Parallel()
	const enough = 300
	var mu sync.Mutex
	found := map[string]int{}
	eachProperty(3000, func(i int, g *temporal.Graph, f *temporal.Formula) {
		want, least := "", enough
		var with []way
		for _, w := range ways {
			if a, work := tryWay(low, w, g, f, enough); a == "true" || a == "false" {
				if want != "" && a != want {
					t.Errorf("property %d is %s and %s", i, want, a)
				}
				want, with, least = a, append(with, w), min(least, work)
			}
		}
		if want == "" {
			return
		}
		mu.Lock()
		defer mu.Unlock()
		found[want]++
		work := 0
		loop, err := testRounds.decide(low, ways, g, f, func(int) error { work++; return nil }, atLimits)
		if most := testRounds.most(least); work > most {
			t.Errorf("property %d: %d questions, want at most %d, since one way needs only %d", i, work, most, least)
		}
		if err != nil || fmt.Sprint(loop == nil) != want {
			t.Errorf("property %d: %v, %v, want %s as with %v", i, loop != nil, err, want, with)
		}
	})
	if found["true"] < 200 || found["false"] < 200 {
		t.Errorf("not enough of these: %v", found)
	}
}

// manySmallGoals has properties of slowRing with n processes. The first nine are about three groups of three, and the last one is about all processes. Each of the first ones takes less work with the cases first, but more problems.
func manySmallGoals(n int) *temporal.Formula {
	return temporal.And(forAll(9, func(p int) *temporal.Formula {
		return temporal.Implies(temporal.And(oneOf(0, 3), oneOf(3, 6), oneOf(6, 9), reacts(9)), notLate(n, p))
	}), temporal.Implies(temporal.And(oneOf(0, n), reacts(n)), notLate(n, 0)))
}

// twoCases has a violation if nothing is too large. Each of its assumptions has two bits, or two cases with one.
func twoCases(count, far int) *temporal.Formula {
	return temporal.Not(forAll(count, func(i int) *temporal.Formula {
		return answers(temporal.Cond(far*i), temporal.Cond(far*i+1), temporal.Cond(far*i+2), temporal.Cond(far*i+3))
	}))
}

// skippedCase needs 11 bits. With 6 bits, it has too many cases for 50 problems, so only a way that skips nothing comes to the one with the violation.
func skippedCase() *temporal.Formula { return twoCases(6, 5) }

// TestOnlyThisWay has properties that only some ways can answer, and one for each way that no other one can. Only for settleLast that is not plain, nobody has found one yet.
func TestOnlyThisWay(t *testing.T) {
	t.Parallel()
	cond := temporal.Cond
	// Both have the same two cases, and each case has bits of its own. So a case of one alone saves nothing, since the other one still needs all of them.
	both := func(goals func(i int) *temporal.Formula) *temporal.Formula {
		return temporal.Or(forAll(4, goals), forAll(4, func(i int) *temporal.Formula { return goals(i + 4) }))
	}
	often := func(far int) func(i int) *temporal.Formula {
		return func(i int) *temporal.Formula {
			return temporal.Infinitely(temporal.And(cond((i+far)%8), temporal.Eventually(cond(i))))
		}
	}
	oftenIn := func(from, to int) *temporal.Formula {
		return forAll(to-from, func(i int) *temporal.Formula { return temporal.Infinitely(cond(from + i)) })
	}
	const processes = 11
	slow, _ := slowRing(processes, 2)
	lost, violated := lostRing(17, 100)
	assumptions, goals := steered()
	only := func(this way) func(way) bool { return func(w way) bool { return w == this } }
	for _, c := range []struct {
		name string
		low  limits
		g    *temporal.Graph
		f    *temporal.Formula
		// is says which ways have the answer.
		is     func(way) bool
		answer string
	}{
		{"a case that is skipped", limits{problems: 50, free: 6, table: usualLimits.table}, ring(30), skippedCase(), func(w way) bool { return w.plain }, "false"},
		{"no case is smaller", limits{problems: 50, free: 7, table: usualLimits.table}, ring(8), temporal.Not(temporal.And(both(often(2)), both(often(3)))), func(w way) bool { return w.plain }, "false"},
		{"only the table is too large", limits{problems: 50, free: 16, table: 13 << 5 * (ruleWords + 1)}, ring(1024), twoCases(3, 9), func(w way) bool { return w.plain }, "false"},
		{"the table is too large without any bits", limits{problems: 50, free: 16, table: 40 * (ruleWords + 1)}, ring(64), temporal.Not(temporal.Or(oftenIn(0, 30), oftenIn(30, 60))), func(w way) bool { return w.plain }, "false"},
		{"a guess that saves problems for the last goal", limits{problems: 80, free: 9, table: usualLimits.table}, slow, manySmallGoals(processes), only(way{order: undecided}), "true"},
		{"the plain ways spend all on the first goal", usualLimits, lost, temporal.And(twoCases(16, 3), violated), only(way{order: casesFirst}), "false"},
		{"few problems, all settled", limits{problems: 17, free: 7, table: 1000}, crashRing(5, false), temporal.Implies(temporal.And(assumptions[1].of(5), assumptions[3].of(5)), goals[1].of(5)), only(way{order: settleLast, plain: true}), "true"},
		{"few bits, all cases", limits{problems: 41, free: 3, table: 2000}, crashRing(4, false), temporal.And(temporal.Implies(temporal.And(assumptions[2].of(4), assumptions[9].of(4)), goals[3].of(4)), twoCases(3, 8)), only(way{order: casesFirst, plain: true}), "false"},
	} {
		for _, w := range ways {
			want := "too large"
			if c.is(w) {
				want = c.answer
			}
			if a, _ := tryWay(c.low, w, c.g, c.f, math.MaxInt); a != want {
				t.Errorf("%s, %+v: %s, want %s", c.name, w, a, want)
			}
		}
		if loop, err := testRounds.decide(c.low, ways, c.g, c.f, never, atLimits); err != nil || fmt.Sprint(loop == nil) != c.answer {
			t.Errorf("%s: %v, %v, want %s", c.name, loop, err, c.answer)
		}
	}
}

// TestTurnsAfterTheMemory checks that a turn that comes to the limit for the memory does not end the others, and that any other error does.
func TestTurnsAfterTheMemory(t *testing.T) {
	t.Parallel()
	g, f := slowRing(5, 20)
	full, broken := errors.New("full"), errors.New("broken")
	for _, c := range []struct {
		err  error
		ends int
		want error
	}{{full, 1, nil}, {full, len(ways) - 1, nil}, {full, len(ways), full}, {broken, 1, broken}} {
		// Each turn has an error of its own. The first one is what counts.
		over := 0
		stopped := false
		_, err := DecideAgain(g, f, func(int) error {
			if over < c.ends {
				stopped = true
				return fmt.Errorf("turn %d: %w", over, c.err)
			}
			return nil
		}, func(err error, out bool) bool {
			if !out {
				t.Errorf("%v takes no way out", err)
			}
			if !stopped || !errors.Is(err, c.err) {
				t.Errorf("again for %v", err)
			}
			over, stopped = over+1, false
			return errors.Is(err, full)
		})
		if !errors.Is(err, c.want) || err != nil && !strings.HasPrefix(err.Error(), "turn 0") {
			t.Errorf("%v in %d turns: %v, want %v", c.err, c.ends, err, c.want)
		}
	}
}
