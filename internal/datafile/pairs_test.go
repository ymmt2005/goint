package datafile

import (
	"bytes"
	"cmp"
	"context"
	"encoding/json/v2"
	"errors"
	"fmt"
	"maps"
	"math"
	"math/rand/v2"
	"runtime"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

func never() error { return nil }

func TestFacts(t *testing.T) {
	g := graphOf(t, `module main {
  type Page = Closed | Paying(int)
  var a: { n: int, page: Page }
  var b: (int, bool)
  var c: Set[(int, str)]
  var d: List[int]
  var e: str -> Page
  var f: Set[int]
  action historyInit = all {
    a' = { n: 2, page: Paying(3) }, b' = (4, true), c' = Set((1, "x"), (2, "y")), d' = [7, 7], e' = Map("ann" -> Closed, "bob" -> Paying(1)), f' = Set(),
  }
  action historyStep = all { a' = a, b' = b, c' = c, d' = d, e' = e, f' = f }
}`)
	for name, want := range map[string]string{
		"a": "a.n = 2; a.page is Paying; a.page.Paying = 3",
		"b": "b._1 = 4; b._2 = true",
		"c": `c.size() = 2; c has (1, "x"); c has (2, "y")`,
		"d": "d.size() = 2; d[0] = 7; d[1] = 7",
		"e": `e.size() = 2; e has the key "ann"; e.get("ann") is Closed; e has the key "bob"; e.get("bob") is Paying; e.get("bob").Paying = 1`,
		"f": "f.size() = 0",
	} {
		v, _ := g.Value(0, slices.Index(g.Vars, name))
		var got []string
		eachFact(name, v, func(f string) { got = append(got, f) })
		if g := strings.Join(got, "; "); g != want {
			t.Errorf("got  %s\nwant %s", g, want)
		}
	}
}

// simplePicker is the rule as manual/src/data-files.md has it, in the simplest form.
type simplePicker struct {
	g *check.Graph
	// steps has all steps as a breadth-first search finds them, depth how many steps lead to each state, and into the last ones of its shortest ways.
	steps []simpleStep
	depth map[uint32]int
	into  map[uint32][]int
	// first has the nearest step for each pair.
	first map[string]int
}

type simpleStep struct {
	from, to, call uint32
	at             place
	// pairs says for each pair of the step whether it is a fact alone.
	pairs map[string]bool
}

func newSimplePicker(g *check.Graph) *simplePicker {
	p := &simplePicker{g: g, depth: map[uint32]int{0: 0}, into: map[uint32][]int{}, first: map[string]int{}}
	queue := []uint32{0}
	for i := 0; i < len(queue); i++ {
		next, calls := g.Steps(queue[i])
		for k := range next {
			s := simpleStep{queue[i], next[k], calls[k], placeOf(i, k), nil}
			s.pairs = p.pairsOf(s)
			p.steps = append(p.steps, s)
			if _, ok := p.depth[s.to]; !ok {
				p.depth[s.to] = p.depth[s.from] + 1
				queue = append(queue, s.to)
			}
			if p.depth[s.to] == p.depth[s.from]+1 {
				p.into[s.to] = append(p.into[s.to], len(p.steps)-1)
			}
		}
	}
	for i, s := range p.steps {
		for q := range s.pairs {
			if _, ok := p.first[q]; !ok {
				p.first[q] = i
			}
		}
	}
	return p
}

func (p *simplePicker) pairsOf(s simpleStep) map[string]bool {
	facts := map[string]bool{"always": true}
	add := func(at string, v value.Value) { eachFact(at, v, func(f string) { facts[f] = true }) }
	for v, name := range p.g.Vars {
		if p.g.Reads[v] {
			x, _ := p.g.Value(s.from, v)
			add(name, x)
		} else {
			x, _ := p.g.Value(s.to, v)
			add(name+"'", x)
		}
	}
	c := p.g.Calls[s.call]
	for _, a := range c.Data {
		add("data "+a.Name, a.Value)
	}
	if c.Refused != nil {
		facts[fmt.Sprint("reasons: ", len(c.Refused))] = true
		for _, r := range c.Refused {
			facts["reason "+r] = true
		}
	}
	if c.Answer != nil {
		add("the answer", c.Answer)
	}
	out := map[string]bool{}
	for f := range facts {
		for g := range facts {
			out[fmt.Sprintf("%q %q %q", c.Action, min(f, g), max(f, g))] = f == g
		}
	}
	return out
}

// way returns a shortest way to a step, and the step. Of several ones, the step chooses.
func (p *simplePicker) way(step int) []int {
	out, random := []int{step}, exec.NewRandom(uint64(p.steps[step].at))
	for s := p.steps[step]; p.depth[s.from] > 0; s = p.steps[out[len(out)-1]] {
		ways := p.into[s.from]
		out = append(out, ways[random.Next()%uint64(len(ways))])
	}
	slices.Reverse(out)
	return out
}

// news returns how many pairs a step has that are not in has.
func (p *simplePicker) news(step int, has map[string]bool, aloneOnly bool) (n int) {
	for q, alone := range p.steps[step].pairs {
		if !has[q] && (alone || !aloneOnly) {
			n++
		}
	}
	return n
}

func (p *simplePicker) cover(has map[string]bool, history []int) {
	for _, s := range history {
		for q := range p.steps[s].pairs {
			has[q] = true
		}
	}
}

// from returns the steps from the state that a step leads to.
func (p *simplePicker) from(step int) (out []int) {
	for i, s := range p.steps {
		if s.from == p.steps[step].to {
			out = append(out, i)
		}
	}
	return out
}

// build adds histories for the targets, as long as all together have at most limit steps.
func (p *simplePicker) build(hs [][]int, targets []int, limit int, aloneOnly bool, goOn int) [][]int {
	has := map[string]bool{}
	for _, h := range hs {
		p.cover(has, h)
	}
	for _, t := range targets {
		h := p.way(t)
		if p.news(t, has, aloneOnly) == 0 || sum(hs)+len(h) > limit {
			continue
		}
		p.cover(has, h)
		for more := 0; more < goOn && sum(hs)+len(h) < limit; more++ {
			best, most := 0, 0
			for _, s := range p.from(h[len(h)-1]) {
				if n := p.news(s, has, aloneOnly); n > most {
					best, most = s, n
				}
			}
			if most == 0 {
				break
			}
			h = append(h, best)
			p.cover(has, h)
		}
		hs = append(hs, h)
	}
	return hs
}

func sum(hs [][]int) (n int) {
	for _, h := range hs {
		n += len(h)
	}
	return n
}

// drop takes out each history whose pairs the others all have, from the last one on.
func (p *simplePicker) drop(hs [][]int, aloneOnly bool) [][]int {
	for i := len(hs) - 1; i >= 0; i-- {
		others := map[string]bool{}
		for j, h := range hs {
			if j != i {
				p.cover(others, h)
			}
		}
		if !slices.ContainsFunc(hs[i], func(s int) bool { return p.news(s, others, aloneOnly) > 0 }) {
			hs = slices.Delete(hs, i, i+1)
		}
	}
	return hs
}

// pick returns the histories for a limit, how many steps they need at least, and how many pairs are missing. ok is false if not even the facts alone fit.
func (p *simplePicker) pick(limit int) (hs [][]int, need, missing int, ok bool) {
	all, alone := map[int]bool{}, map[int]bool{}
	for q, s := range p.first {
		all[s] = true
		if p.steps[s].pairs[q] {
			alone[s] = true
		}
	}
	// choose tries the nearest step first and the farthest one first, and takes the shorter choice.
	choose := func(steps map[int]bool, aloneOnly bool) (best [][]int) {
		near := slices.Sorted(maps.Keys(steps))
		far := slices.Clone(near)
		slices.Reverse(far)
		for i, targets := range [][]int{near, far} {
			if hs := p.drop(p.build(nil, targets, math.MaxInt, aloneOnly, math.MaxInt), aloneOnly); i == 0 || sum(hs) < sum(best) {
				best = hs
			}
		}
		return best
	}
	targets := slices.Sorted(maps.Keys(all))
	hs = choose(all, false)
	if need = sum(hs); need > limit {
		if hs = choose(alone, true); sum(hs) > limit {
			return nil, min(need, sum(hs)), 0, false
		}
		mixed := func(s int) uint64 { return exec.NewRandom(uint64(p.steps[s].at)).Next() }
		slices.SortFunc(targets, func(a, b int) int { return cmp.Compare(mixed(a), mixed(b)) })
		for {
			more := p.build(slices.Clone(hs), targets, limit, false, 100)
			if len(more) == len(hs) {
				break
			}
			hs = p.drop(more, false)
		}
	}

	// The extra steps of each history: two that change a variable that some step reads, and one that changes only others. Each time, it is the call that is there the least.
	used := map[uint32]int{}
	for _, h := range hs {
		for _, s := range h {
			used[p.steps[s].call]++
		}
	}
	for i := range hs {
		for _, read := range []bool{true, true, false} {
			next := slices.DeleteFunc(p.from(hs[i][len(hs[i])-1]), func(s int) bool {
				from, to := p.steps[s].from, p.steps[s].to
				changes := false
				for v, reads := range p.g.Reads {
					x, _ := p.g.Value(from, v)
					y, _ := p.g.Value(to, v)
					changes = changes || reads && !value.Equal(x, y)
				}
				return from == to || changes != read
			})
			if len(next) == 0 || sum(hs) == limit {
				continue
			}
			s := slices.MinFunc(next, func(a, b int) int { return cmp.Compare(used[p.steps[a].call], used[p.steps[b].call]) })
			used[p.steps[s].call]++
			hs[i] = append(hs[i], s)
		}
	}
	slices.SortStableFunc(hs, func(a, b []int) int { return cmp.Compare(len(a), len(b)) })
	has := map[string]bool{}
	for _, h := range hs {
		p.cover(has, h)
	}
	return hs, need, len(p.first) - len(has), true
}

func pickerOf(t *testing.T, g *check.Graph) *picker {
	t.Helper()
	p, err := newPicker(never, g, g.Vars, stepName)
	if err != nil {
		t.Fatal(err)
	}
	return p
}

// TestPickByRule compares the choice with the simplest form of the rule for random specs, without a limit and with several ones.
func TestPickByRule(t *testing.T) {
	const seeds = 250
	runs, limited, few := 0, 0, 0
	for seed := range uint64(seeds) {
		p, m, err := specgen.Load(specgen.NewModel(seed, specgen.Options{Depth: 2, Passed: true, Nested: true, Tests: 1}).Files)
		if err != nil {
			t.Fatal(err)
		}
		program, err := compile.Module(p, m, []string{"init", "step"}, nil)
		if err != nil {
			t.Fatal(err)
		}
		_, g, err := check.Visit(t.Context(), program, check.Options{Calls: stepName})
		if err != nil {
			t.Fatal(err)
		}
		if g.Len() > 300 {
			continue
		}
		if seed%2 == 0 {
			// These specs have no reasons to refuse and no answers, so the calls get some here. Only the facts matter for the choice, and not whether a state changes.
			rnd := rand.New(rand.NewPCG(seed, 2))
			for i := range g.Calls {
				c := &g.Calls[i]
				if c.Refused = []string{}; rnd.IntN(3) == 0 {
					c.Refused = [][]string{{"a"}, {"b"}, {"a", "b"}}[rnd.IntN(3)]
				} else if rnd.IntN(2) == 0 {
					c.Answer = value.NewStr(fmt.Sprint("answer ", rnd.IntN(3)))
				}
			}
		}
		simple := newSimplePicker(g)
		// Some steps notice a mutant.
		rnd, mutants := rand.New(rand.NewPCG(seed, 1)), map[place][]pair{}
		for m := range uint32(rnd.IntN(4)) {
			if len(simple.steps) > 0 {
				i, name := rnd.IntN(len(simple.steps)), fmt.Sprint("mutant ", m)
				simple.steps[i].pairs[name], simple.first[name] = true, i
				mutants[simple.steps[i].at] = append(mutants[simple.steps[i].at], pair{action: mutantAction, x: m})
			}
		}
		_, full, _, _ := simple.pick(1 << 30)
		pairs := 0
		for q, s := range simple.first {
			if !simple.steps[s].pairs[q] && !strings.Contains(q, `"always"`) {
				pairs++
			}
		}
		for _, limit := range []int{1 << 30, full, full - 1, full * 3 / 4, full / 2, full / 4} {
			if limit <= 0 {
				continue
			}
			want, need, missing, ok := simple.pick(limit)
			for _, workers := range []int{1, 5} {
				before := runtime.GOMAXPROCS(workers)
				p := pickerOf(t, g)
				p.mutants = mutants
				if workers > 1 {
					// The specs have no value with 64 facts.
					p.large = 3
				}
				got, err := p.pick(limit, "MaxSteps")
				runtime.GOMAXPROCS(before)
				if lack := (*stepsError)(nil); errors.As(err, &lack) {
					if ok || !lack.Few || lack.Need != need {
						t.Fatalf("seed %d, limit %d: got %v, want %v and %d steps", seed, limit, err, ok, need)
					}
					few++
					continue
				}
				if err != nil || !ok {
					t.Fatalf("seed %d, limit %d: got %v, want %v", seed, limit, err, ok)
				}
				if len(got.histories) != len(want) || got.steps != sum(want) || got.steps > limit {
					t.Fatalf("seed %d, limit %d, %d workers: got %d histories with %d steps, want %d with %d", seed, limit, workers, len(got.histories), got.steps, len(want), sum(want))
				}
				if (got.lack != nil) != (missing > 0) || got.lack != nil && (got.lack.Missing != missing || got.lack.Pairs != pairs || got.lack.Need != need) {
					t.Fatalf("seed %d, limit %d: got %+v, want %d of %d missing, and room for all with %d", seed, limit, got.lack, missing, pairs, need)
				}
				if got.lack != nil {
					limited++
				}
				for i, h := range got.histories {
					states, calls := []uint32{0}, []uint32(nil)
					for _, s := range want[i] {
						states, calls = append(states, simple.steps[s].to), append(calls, simple.steps[s].call)
					}
					if r := p.run(h); !slices.Equal(r.states, states) || !slices.Equal(r.calls, calls) {
						t.Fatalf("seed %d, limit %d, %d workers: history %d is %v, want the states %v and the calls %v", seed, limit, workers, i, r, states, calls)
					}
				}
				runs += len(got.histories)
			}
		}
	}
	t.Logf("%d runs; %d times a pair was missing, and %d times a fact alone", runs, limited, few)
	if runs < 1000 || limited < 100 || few < 20 {
		t.Error("too few of them")
	}
}

// shop is a module with buyers and a seat. The tests put mutants above LINE.
const shop = `module main {
  var sold: int
  var seen: int
  var paid: str -> bool
  //LINE
  pure def more(n: int): int = n + 1
  //TAKE
  action take(b) = all { not(paid.get(b)), sold < 2, sold' = more(sold), paid' = paid.set(b, true), seen' = seen }
  //LOOK
  action look = all { sold' = sold, paid' = paid, nondet k = Set(7, 8).oneOf() seen' = k }
  action historyInit = all { sold' = 0, seen' = 0, paid' = Map("ann" -> false, "bob" -> false, "eve" -> false) }
  //LAST
  action historyStep = any { { nondet b = paid.keys().oneOf() take(b) }, look, all { seen == 8, sold' = 9, seen' = 0, paid' = paid } }
}`

// TestMutantsInHistories checks that the histories have the step that notices a mutant, also if it has no new pair of facts.
func TestMutantsInHistories(t *testing.T) {
	const vars = 4
	var text strings.Builder
	text.WriteString("module main {\n  var n: int\n")
	var stay, start []string
	for v := range vars {
		fmt.Fprintf(&text, "  var v%d: bool\n", v)
		stay, start = append(stay, fmt.Sprintf("v%d' = v%[1]d", v)), append(start, fmt.Sprintf("v%d' = false", v))
	}
	text.WriteString("  action look = all {\n")
	for m := range 1 << vars {
		var is []string
		for v := range vars {
			is = append(is, fmt.Sprintf("v%d == %v", v, m>>v&1 == 1))
		}
		fmt.Fprintf(&text, "    //goint:mutant m%d\n    //@breaks none\n    //@- true,\n    //@+ not(%s),\n", m, strings.Join(is, " and "))
	}
	fmt.Fprintf(&text, "    true,\n    n' = n, %s }\n", strings.Join(stay, ", "))
	step := []string{"look"}
	for v := range vars {
		others := slices.Delete(slices.Clone(stay), v, v+1)
		fmt.Fprintf(&text, "  action turn%d = all { v%[1]d' = not(v%[1]d), n' = n, %s }\n", v, strings.Join(others, ", "))
		step = append(step, fmt.Sprintf("turn%d", v))
	}
	fmt.Fprintf(&text, "  action historyInit = all { n' = 0, %s }\n  action historyStep = any { %s }\n}", strings.Join(start, ", "), strings.Join(step, ", "))

	d, err := makeText(t, text.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	var file struct {
		Histories [][]map[string]any `json:"histories"`
	}
	if err := json.Unmarshal(d.JSON, &file); err != nil {
		t.Fatal(err)
	}
	looked := map[string]bool{}
	for _, h := range file.Histories {
		state := map[string]any{}
		for _, changes := range h {
			if s, ok := changes["step"].(map[string]any); ok && s["action"] == "look" {
				looked[fmt.Sprint(state)] = true
			}
			delete(changes, "step")
			maps.Copy(state, changes)
		}
	}
	if len(looked) != 1<<vars {
		t.Errorf("the histories look in %d states, and each of the %d mutants is wrong in another one", len(looked), 1<<vars)
	}
}

// TestManySteps checks that a state with many steps takes no time that grows with their square.
func TestManySteps(t *testing.T) {
	const text = "module main {\n  var n: int\n  action go(k) = n' = n\n  action historyInit = n' = 0\n  action historyStep = { nondet k = 1.to(%d).oneOf() go(k) }\n}"
	// Without the counts of the last time, this takes minutes.
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	d, err := Make(ctx, Options{File: "main.qnt", Histories: true, Read: func(string) ([]byte, error) { return fmt.Appendf(nil, text, 60_000), nil }})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(d.Summary, "1 history with 60000 steps") {
		t.Errorf("got %s", d.Summary)
	}
}

// TestUnusedValues checks that a value that no step has needs no memory for its facts.
func TestUnusedValues(t *testing.T) {
	for name, text := range map[string]string{
		// A step reads s, but there is none from the last state.
		"end": "module main {\n  var s: Set[int]\n  action go = all { s.size() < 2, s' = 1.to(1000000) }\n  action historyInit = s' = Set()\n  action historyStep = go\n}",
		// No step reads s, so only its values after a step count.
		"start": "module main {\n  var n: int\n  var s: Set[int]\n  action go = all { n < 2, n' = n + 1, s' = Set() }\n  action historyInit = all { n' = 0, s' = 1.to(1000000) }\n  action historyStep = go\n}",
	} {
		t.Run(name, func(t *testing.T) {
			p := pickerOf(t, callsOf(t, text))
			if n := len(p.facts.numbers); n > 10 {
				t.Errorf("got %d facts", n)
			}
		})
	}
}

// TestLooks checks that each loop over the histories and their steps looks for a reason to stop.
func TestLooks(t *testing.T) {
	const long = "module main {\n  var n: int\n  action go = all { n < 20000, n' = n + 1 }\n  action historyInit = n' = 0\n  action historyStep = go\n}"
	const large = "module main {\n  var s: Set[int]\n  action go = s' = s\n  action historyInit = s' = 1.to(1000)\n  action historyStep = go\n}"
	const wide = "module main {\n  var n: int\n  action go(k) = n' = n\n  action historyInit = n' = 0\n  action historyStep = { nondet k = 1.to(20000).oneOf() go(k) }\n}"
	looks := 0
	picker := func(text string) *picker {
		p := pickerOf(t, callsOf(t, text))
		p.stop = func() error { looks++; return nil }
		return p
	}
	check := func(what string, least int, do func() error) {
		t.Helper()
		looks = 0
		if err := do(); err != nil {
			t.Fatal(err)
		}
		if looks < least {
			t.Errorf("%s: goint looked %d times, want %d or more", what, looks, least)
		}
	}
	p := picker(long)
	c, h := p.cover(false), history{}
	for i := range 20_000 {
		h = append(h, placeOf(i, 0))
	}
	check("many new steps", 15, func() error { return c.add(h) })
	check("many old steps", 15, func() error { return c.add(h) })
	check("many histories", 15, func() error { _, err := p.addExtra(slices.Repeat([]history{h[:1]}, 20_000), 0); return err })
	p = picker(large)
	check("a step with many facts", 400, func() error { return p.cover(false).add(history{placeOf(0, 0)}) })
	p = picker(wide)
	check("many next steps", 15, func() error { _, err := p.addExtra([]history{{placeOf(0, 0)}}, 2); return err })
}

// TestKnownPairs checks that goint does not look at the pairs of a large value again for each next step from a state, and not at all if there is no room for the step.
func TestKnownPairs(t *testing.T) {
	p := pickerOf(t, callsOf(t, `module main {
  var s: Set[int]
  action remove(k) = all { s.size() > 98, s.contains(k), s' = s.exclude(Set(k)) }
  action historyInit = s' = 1.to(100)
  action historyStep = { nondet k = 1.to(100).oneOf() remove(k) }
}`))
	var looks atomic.Int64
	p.stop = func() error { looks.Add(1); return nil }
	// goint can try the same steps many times under a limit.
	if _, left, err := p.cover(false).build([]place{placeOf(0, 0), placeOf(0, 1)}, 0, 0); err != nil || len(left) != 2 || looks.Load() > 0 {
		t.Errorf("without room: goint looked %d times, %d steps left, %v", looks.Load(), len(left), err)
	}
	got, err := p.pick(defaultMaxSteps, "MaxSteps")
	if err != nil || len(got.histories) != 100 {
		t.Fatalf("got %d histories, %v", len(got.histories), err)
	}
	// There are 5,050 pairs in the set, and the histories visit about 200 states in each of two tries. Each state has 100 next steps.
	if most := 20 * 5050 * 2 * 200 / 1024; looks.Load() > int64(most) {
		t.Errorf("goint looked %d times, want %d or fewer", looks.Load(), most)
	}
}

// TestSameCall checks that the order in which an action chooses its data makes no other call: a test cannot see it.
func TestSameCall(t *testing.T) {
	const text = `module main {
  var n: int
  action a = any {
    { nondet k = Set(1, 2).oneOf() nondet j = Set(1, 2).oneOf() all { n < 3, n' = k + 10 * j } },
    //goint:mutant swaps
    //@breaks none
    //@- nondet j = Set(1, 2).oneOf() nondet k = Set(1, 2).oneOf()
    //@+ nondet k = Set(1, 2).oneOf() nondet j = Set(1, 2).oneOf()
    { nondet j = Set(1, 2).oneOf() nondet k = Set(1, 2).oneOf() all { n < 3, n' = 100 + k } } }
  action historyInit = n' = 0
  action historyStep = a
}`
	d, err := makeText(t, text, true)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"a(j = 1, k = 1) can lead from one state to different ones", "no step can notice these mutants: swaps"} {
		if !slices.ContainsFunc(d.Notes, func(n string) bool { return strings.HasPrefix(n, want) }) {
			t.Errorf("got the notes %q, want %q", d.Notes, want)
		}
	}
}

// TestNotice checks which step is the nearest one to notice a mutant.
func TestNotice(t *testing.T) {
	for _, c := range []struct{ line, old, new, want string }{
		// Of the next states, the one in which eve has paid comes first.
		{"//TAKE", "sold < 2", "sold < 1", `{sold: 1} take(b = "bob")`},
		{"//TAKE", "sold < 2", "sold < 3", "never"},
		{"//TAKE", "paid.set(b, true)", `paid.set("ann", true)`, `{sold: 0} take(b = "eve")`},
		{"//LINE", "n + 1", "n + 2", `{sold: 0} take(b = "eve")`},
		{"//LINE", "n + 1", "1 / n", `{sold: 0} take(b = "eve")`},
		{"//LINE", "n + 1", "if (n == 1) 1 / 0 else 1", `{sold: 1} take(b = "bob")`},
		// A mistake for one choice is not one for the next choice.
		{"//TAKE", "sold < 2", `sold < (if (b == "ann") 1 / 0 else 2)`, `{sold: 0} take(b = "ann")`},
		{"//LAST", "take(b)", `if (b == "ann") all { 1 / sold > 0, take(b) } else take(b)`, `{sold: 0} take(b = "ann")`},
		// The mutant uses the variables in another order.
		{"//TAKE", "not(paid.get(b)), sold < 2", "seen < 9, sold < 2, not(paid.get(b))", "never"},
		{"//TAKE", "sold < 2", "sold < 2, seen < 8", `{sold: 0} take(b = "eve")`},
		// The first of all steps notices it.
		{"//LOOK", "Set(7, 8)", "Set(8)", "{sold: 0} look(k = 7)"},
		// A step without an action has the name of the whole step.
		{"//LAST", "seen == 8", "seen > 6", "never"},
		{"//LAST", "sold' = 9", "sold' = 8", "{sold: 0} historyStep"},
	} {
		// The histories do not use the module with the second mutant.
		text := "module other {\n  //goint:mutant other\n  //@breaks small\n  //@- 1\n  //@+ 2\n  pure val N = 1\n}\n" + strings.Replace(shop, c.line, "//goint:mutant m\n  //@breaks small\n  //@- "+c.old+"\n  //@+ "+c.new, 1)
		o := Options{File: "main.qnt", init: initName, step: stepName, Read: func(string) ([]byte, error) { return []byte(text), nil }}
		p, m, err := specgen.Load(map[string]string{"main.qnt": text})
		if err != nil {
			t.Fatal(err)
		}
		all, err := mutant.ReadAll(p)
		if err != nil {
			t.Fatal(err)
		}
		mutants := mutantsOf(p, m, all)
		if len(mutants) != 1 {
			t.Fatalf("got %d mutants", len(mutants))
		}
		picker := pickerOf(t, callsOf(t, text))
		mutants[0].Pos.File.Path = "main.qnt"
		design, err := compile.Module(p, m, []string{initName, stepName}, nil)
		if err != nil {
			t.Fatal(err)
		}
		none, err := picker.noticeAll(o, "main", design.Vars, mutants)
		if err != nil {
			t.Fatal(err)
		}
		got := "never"
		for at := range picker.mutants {
			h := picker.run(picker.path(at))
			sold, _ := picker.g.Value(h.states[len(h.states)-2], slices.Index(picker.names, "sold"))
			call := picker.g.Calls[h.calls[len(h.calls)-1]]
			got = fmt.Sprintf("{sold: %v} %v", sold, exec.Event{Name: call.Action, Args: call.Data})
		}
		if got != c.want || (got == "never") != (len(none) == 1) {
			t.Errorf("%s for %s: got %s, want %s", c.new, c.old, got, c.want)
		}
	}
}

// callsOf is graphOf with the calls.
func callsOf(t *testing.T, text string) *check.Graph {
	t.Helper()
	p, m, err := specgen.Load(map[string]string{"main.qnt": text})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, m, []string{initName, stepName}, nil)
	if err != nil {
		t.Fatal(err)
	}
	_, g, err := check.Visit(t.Context(), program, check.Options{Calls: stepName})
	if err != nil {
		t.Fatal(err)
	}
	return g
}

// longPairs is a spec with 2 * n + 2 states, in which each n needs the whole way from the start.
func longPairs(n int) string {
	return fmt.Sprintf(`module main {
  var n: int
  var done: bool
  action go = all { not(done), n < %d, n' = n + 1, done' = false }
  action stop = all { not(done), n' = n, done' = true }
  action historyInit = all { n' = 0, done' = false }
  action historyStep = any { go, stop }
}`, n)
}

// TestLimitOfFacts checks that going on makes no limit too small for the facts alone. The way of the first history to go is long and ends far from 15.
func TestLimitOfFacts(t *testing.T) {
	const text = "module main {\n  var n: int\n  action go(k) = any {\n    all { k == 0, n < 30, n' = n + 1 },\n    all { k == 7, or { n == 0, n == 15 }, n' = 99 },\n  }\n" +
		"  action historyInit = n' = 0\n  action historyStep = { nondet k = Set(0, 7).oneOf() go(k) }\n}"
	make := func(limit int) (*Data, error) {
		return Make(t.Context(), Options{File: "main.qnt", Histories: true, MaxSteps: limit, Read: func(string) ([]byte, error) { return []byte(text), nil }})
	}
	if d, err := make(31); err != nil || len(d.Notes) != 1 {
		t.Errorf("got %v, %v", d, err)
	}
	if _, err := make(30); err == nil || !strings.Contains(err.Error(), "need 31 steps") {
		t.Errorf("got %v", err)
	}
}

// TestDefaultLimit checks that too many steps are an error or a warning, unless the user has set the limit, also to the same number.
func TestDefaultLimit(t *testing.T) {
	make := func(n, limit int) (*Data, error) {
		// No option helps if the facts alone do not fit.
		return Make(t.Context(), Options{File: "main.qnt", Histories: true, MaxSteps: limit, Partial: true, Read: func(string) ([]byte, error) { return []byte(longPairs(n)), nil }})
	}
	// The ways to stop are 1 + 2 + ... + n + 1 steps long, and that with the last n has all others with go in it.
	if d, err := make(445, 0); err != nil || len(d.Notes) != 0 || d.Warning != "" || !strings.HasPrefix(d.Summary, "446 histories with 99681 steps, ") {
		t.Errorf("got %v, %v", d.Summary, err)
	}
	// The facts alone need all of them, too.
	want := &stepsError{Limit: defaultMaxSteps, Need: 100128, Few: true, Most: []string{"n (447)", "done (1)"}, Key: "MaxSteps"}
	for _, limit := range []int{0, defaultMaxSteps} {
		if _, err := make(446, limit); err == nil || err.Error() != want.Error() {
			t.Errorf("limit %d: got %v, want %v", limit, err, want)
		}
	}
	if _, err := make(446, 100128); err != nil {
		t.Error(err)
	}
	// goint counts up to 2,000,000 steps.
	if _, err := make(1998, 0); err == nil || !strings.Contains(err.Error(), "the histories need 1999000 steps ") {
		t.Errorf("got %v", err)
	}
	if _, err := make(2000, 0); err == nil || !strings.Contains(err.Error(), "goint looked for histories with all of them, and gave up at 2000000 steps. Make the model smaller.") {
		t.Errorf("got %v", err)
	}
	// This has 800 million steps, too many to write them down.
	many := &stepsError{Limit: defaultMaxSteps, Few: true, Most: []string{"n (40001)", "done (1)"}}
	if _, err := make(40_000, 0); err == nil || err.Error() != many.Error() {
		t.Errorf("got %v, want %v", err, many)
	}

	// Here, only pairs do not fit.
	grid := func(n, limit int, partial bool) (*Data, error) {
		text := fmt.Sprintf(`module main {
  var a: int
  var b: int
  action right = all { a < %d, a' = a + 1, b' = b }
  action up = all { b < %d, a' = a, b' = b + 1 }
  action historyInit = all { a' = 0, b' = 0 }
  action historyStep = any { right, up }
}`, n, n)
		return Make(t.Context(), Options{File: "main.qnt", Histories: true, MaxSteps: limit, Partial: partial, Read: func(string) ([]byte, error) { return []byte(text), nil }})
	}
	const lack = "39% of the pairs of facts do not fit into 100000 steps."
	const advice = lack + " Set MaxSteps to 120200 to have all of them, or to 100000 to accept this.\nMost facts come from a (201), b (201)."
	if _, err := grid(200, 0, false); err == nil || err.Error() != advice {
		t.Errorf("got %v", err)
	}
	// manual/src/data-files.md shows this.
	const missing = `"missing": {"pairs": 31595, "of": 80400}, `
	var texts [][]byte
	for _, c := range []struct {
		limit   int
		warning string
		notes   []string
		missing string
	}{
		{0, advice, nil, missing},
		{defaultMaxSteps, "", []string{lack + " 120200 have room for all of them"}, missing},
		{120200, "", nil, ""},
	} {
		d, err := grid(200, c.limit, true)
		if err != nil {
			t.Fatal(err)
		}
		if d.Warning != c.warning || !slices.Equal(d.Notes, c.notes) || d.Limit != check.NoLimit {
			t.Errorf("limit %d: got the warning %q and the notes %q", c.limit, d.Warning, d.Notes)
		}
		if want := `{"version": 1, ` + c.missing + `"histories": [`; !strings.HasPrefix(string(d.JSON), want) {
			t.Errorf("limit %d: the file begins with %.80s, want %s", c.limit, d.JSON, want)
		}
		texts = append(texts, d.JSON)
	}
	// To accept the limit changes only what goint says.
	if !bytes.Equal(texts[0], texts[1]) {
		t.Error("the files with and without the default limit are not the same")
	}
}

// TestFarMore has a model whose facts alone need few steps, but the pairs millions: some are only at the end of a long way, and each history ends there.
func TestFarMore(t *testing.T) {
	const text = `module main {
  var a: int
  var b: int
  var mode: int
  action tick = all { mode == 0, a < 200, a' = if (b == 199) a + 1 else a, b' = (b + 1) % 200, mode' = 0 }
  action jump(k) = all { a == 0, b == 0, mode == 0, a' = k, b' = if (k == 200) 0 else k, mode' = 1 }
  action stop = all { mode < 2, a' = a, b' = b, mode' = 2 }
  action historyInit = all { a' = 0, b' = 0, mode' = 0 }
  action historyStep = any { tick, { nondet k = 0.to(200).oneOf() jump(k) }, stop }
}`
	make := func(limit int) (*Data, error) {
		return Make(t.Context(), Options{File: "main.qnt", Histories: true, MaxSteps: limit, Read: func(string) ([]byte, error) { return []byte(text), nil }})
	}
	const lack = " of the pairs of facts do not fit into 100000 steps"
	if _, err := make(0); err == nil || !strings.Contains(err.Error(), lack+". goint looked for histories with all of them, and gave up at 2000000 steps. Set MaxSteps to 100000 to accept this.") {
		t.Errorf("got %v", err)
	}
	if d, err := make(defaultMaxSteps); err != nil || len(d.Notes) != 1 || !strings.HasSuffix(d.Notes[0], lack+". goint looked for histories with all of them, and gave up at 2000000 steps") {
		t.Errorf("got %+v, %v", d, err)
	}
}

// TestShare checks that a limit leaves room for each part of the model. In this one, a history could go on for 10,000 steps.
func TestShare(t *testing.T) {
	g := callsOf(t, `module main {
  var part: int
  action first(k) = all { part == 0, k < 10, part' = k }
  action second(j, k) = all { part == 1, part' = part }
  action third(j, k) = all { part == 2, part' = part }
  action historyInit = part' = 0
  action historyStep = {
    nondet j = 1.to(100).oneOf()
    nondet k = 1.to(100).oneOf()
    any { first(k), second(j, k), third(j, k) }
  }
}`)
	p := pickerOf(t, g)
	got, err := p.pick(3000, "MaxSteps")
	if err != nil {
		t.Fatal(err)
	}
	steps, longest := map[string]int{}, 0
	for _, h := range got.histories {
		longest = max(longest, len(h))
		for _, c := range p.run(h).calls {
			steps[g.Calls[c].Action]++
		}
	}
	// Two steps lead to a pair, and 100 more can follow. There is no room for extra steps.
	if steps["second"] < 1000 || steps["third"] < 1000 || longest != 102 {
		t.Errorf("got %v, and up to %d steps in a history", steps, longest)
	}
}

// TestNotes checks what goint says about steps that a test cannot follow, and that actions without a name get that of the step.
func TestNotes(t *testing.T) {
	spec := func(step string) string {
		return "module main {\n  var n: int\n  var did: str\n  action inside = { nondet k = Set(1, 2).oneOf() all { n' = k, did' = \"in\" } }\n  action go(k) = all { n' = k, did' = \"go\" }\n" +
			"  action outside(b) = { nondet k = Set(1, 2).oneOf() either(b, k) }\n  action either(b, k) = all { n' = k, did' = \"either\" }\n" +
			"  action hidden(b) = any { all { b, n' = 1, did' = \"x\" }, all { b, n' = 2, did' = \"x\" } }\n" +
			"  action historyInit = all { n' = 0, did' = \"\" }\n  action historyStep = " + step + "\n}"
	}
	for step, want := range map[string]string{
		"inside":                                 "",
		"{ nondet k = Set(1, 2).oneOf() go(k) }": "",
		"outside(true)":                          "",
		"any { hidden(true), go(3) }":            "hidden(b = true) can lead from one state to different ones",
		"any { all { n' = 1, did' = \"x\" }, all { n' = 2, did' = \"x\" } }": "historyStep can lead from one state to different ones",
	} {
		d, err := makeText(t, spec(step), true)
		if err != nil {
			t.Fatal(err)
		}
		if got := strings.Join(d.Notes, "; "); !strings.HasPrefix(got, want) || (got == "") != (want == "") {
			t.Errorf("%s: got %q, want %q", step, got, want)
		}
	}
	// The action of another module can have the name of the step.
	two := "module other {\n  import base.*\n  action historyStep = n' = 1\n}\nmodule base {\n  var n: int\n}\nmodule main {\n  import base.*\n  import other as o\n  export base.*\n" +
		"  action historyInit = n' = 0\n  action historyStep = any { o::historyStep, n' = 2 }\n}"
	if d, err := makeText(t, two, true); err != nil || len(d.Notes) != 1 || !strings.HasPrefix(d.Notes[0], "historyStep can lead from one state to different ones") {
		t.Errorf("got %v, %v", d, err)
	}
	// did is only for the test. So the histories have each value of it after a step, and none before.
	g := callsOf(t, spec("all { n < 9, inside }"))
	if p := pickerOf(t, g); len(p.after) != 1 || g.Vars[p.after[0]] != "did" {
		t.Errorf("got %v after a step", p.after)
	}
}

// TestOtherMutants checks what goint says about mutants that it cannot compare with the design.
func TestOtherMutants(t *testing.T) {
	const text = `module main {
  type Number = int
  type Size = Small | Large(int)
  //goint:mutant more
  //@breaks small
  %s
}`
	design := []string{"var n: int", "action historyInit = n' = 0", "action historyStep = n' = 1 - n"}
	compare := func(design []string, mutant ...string) (*Data, error) {
		lines := slices.Concat(prefixed("//@- ", design), prefixed("//@+ ", mutant), design)
		return makeText(t, fmt.Sprintf(text, strings.Join(lines, "\n  ")), true)
	}
	const (
		note  = "goint cannot look for steps that notice these mutants, since they change which variables there are, or their types: more"
		never = "no step can notice these mutants: more"
	)
	for _, c := range []struct{ variable, init, step, want string }{
		{"var n: int var m: int", "all { n' = 0, m' = 0 }", "all { n' = 1 - n, m' = m }", note},
		{"var n: bool", "n' = false", "n' = not(n)", note},
		{"var n: Size", "n' = Small", "n' = match n { | Small => Large(1) | Large(_) => Small }", note},
		{"var n: Set[int]", "n' = Set(0)", "n' = n.map(i => 1 - i)", note},
		// Another name for the same type.
		{"var n: Number", "n' = 0", "n' = 1 - n", never},
	} {
		d, err := compare(design, c.variable, "action historyInit = "+c.init, "action historyStep = "+c.step)
		if err != nil || !slices.Equal(d.Notes, []string{c.want}) {
			t.Errorf("%s: got %v, %v", c.variable, d, err)
		}
	}
	// These differ only deep inside.
	deep := []string{"var n: List[{ a: int, b: Set[int] }]", "action historyInit = n' = [{ a: 1, b: Set(1) }]", "action historyStep = n' = [{ a: 1 - n[0].a, b: n[0].b }]"}
	if d, err := compare(deep, "var n: List[{ a: int, b: Set[bool] }]", "action historyInit = n' = [{ a: 1, b: Set(true) }]", "action historyStep = n' = [{ a: 1 - n[0].a, b: n[0].b.map(x => not(x)) }]"); err != nil || !slices.Equal(d.Notes, []string{note}) {
		t.Errorf("got %v, %v", d, err)
	}
	if d, err := compare(design, "var n: int", design[1], "action historyStep = n' = zzz"); err == nil || !strings.HasPrefix(err.Error(), `main.qnt:4:3: the mutant "more": `) || !strings.Contains(err.Error(), "zzz") {
		t.Errorf("got %v, %v", d, err)
	}
}

func prefixed(prefix string, lines []string) (out []string) {
	for _, l := range lines {
		out = append(out, prefix+l)
	}
	return out
}

// TestPairsMemory checks that the pairs count for the limit on the memory.
func TestPairsMemory(t *testing.T) {
	// With 2000 elements, a state has as many facts, and so two million pairs. The graph is small.
	// The pairs must need several times the limit: goint only sees what a garbage collection has found, and there is not always one in time if they need little more.
	size := 2000
	o := Options{File: "main.qnt", Histories: true, MaxHeap: 25_000_000, Read: func(string) ([]byte, error) {
		return fmt.Appendf(nil, `module main {
  var s: Set[int]
  action go(k) = s' = s.exclude(Set(k))
  action historyInit = s' = 1.to(%d)
  action historyStep = { nondet k = 1.to(3).oneOf() go(k) }
}`, size), nil
	}}
	if _, err := Make(t.Context(), o); !limited(err) {
		t.Errorf("got %v, want the limit on the memory", err)
	}
	size = 100
	if _, err := Make(t.Context(), o); err != nil {
		t.Error(err)
	}

	// This value needs little memory, since all its parts are the same. But it has a billion facts.
	const shared = "module main {\n  var n: List[List[Set[int]]]\n  action historyInit = n' = []\n" +
		"  action historyStep = n' = 1.to(1000).fold([], (l, _) => l.append(1.to(1000).fold([], (m, _) => m.append(1.to(1000)))))\n}"
	o.Read, o.MaxHeap = func(string) ([]byte, error) { return []byte(shared), nil }, 200_000_000
	if _, err := Make(t.Context(), o); !limited(err) {
		t.Errorf("a value with many facts: got %v, want the limit on the memory", err)
	}

	// Here, a single value has all the facts, and 5 billion pairs.
	const large = "module main {\n  var n: int\n  action go(s) = n' = 1\n  action historyInit = n' = 0\n  action historyStep = go(1.to(100000))\n}"
	o.Read, o.MaxHeap = func(string) ([]byte, error) { return []byte(large), nil }, 200_000_000
	if _, err := Make(t.Context(), o); !limited(err) {
		t.Errorf("got %v, want the limit on the memory", err)
	}
}

// TestStopInMutant checks that nobody has to wait for a mutant with a step that takes very long.
func TestStopInMutant(t *testing.T) {
	const text = "module main {\n  var n: int\n  //goint:mutant slow\n  //@breaks small\n  //@- 1.to(2)\n  //@+ 1.to(2^40)\n  action go = { nondet k = 1.to(2).oneOf() all { k < 3, n < 2, n' = k } }\n" +
		"  action historyInit = n' = 0\n  action historyStep = go\n}"
	ctx, cancel := context.WithTimeout(t.Context(), 200*time.Millisecond)
	defer cancel()
	before := time.Now()
	_, err := Make(ctx, Options{File: "main.qnt", Histories: true, Read: func(string) ([]byte, error) { return []byte(text), nil }})
	if took := time.Since(before); !errors.Is(err, context.DeadlineExceeded) || took > 20*time.Second {
		t.Errorf("got %v after %v", err, took)
	}
}
