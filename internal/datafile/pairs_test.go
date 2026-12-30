package datafile

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"maps"
	"runtime"
	"slices"
	"strings"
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
	// steps has all steps as a breadth-first search finds them, and by the one that leads to each state, or -1.
	steps []simpleStep
	by    map[uint32]int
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
	p := &simplePicker{g: g, by: map[uint32]int{0: -1}, first: map[string]int{}}
	queue := []uint32{0}
	for i := 0; i < len(queue); i++ {
		next, calls := g.Steps(queue[i])
		for k := range next {
			s := simpleStep{queue[i], next[k], calls[k], placeOf(i, k), nil}
			s.pairs = p.pairsOf(s)
			p.steps = append(p.steps, s)
			if _, ok := p.by[s.to]; !ok {
				p.by[s.to] = len(p.steps) - 1
				queue = append(queue, s.to)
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
	out := map[string]bool{}
	for f := range facts {
		for g := range facts {
			out[fmt.Sprintf("%q %q %q", c.Action, min(f, g), max(f, g))] = f == g
		}
	}
	return out
}

// way returns the shortest way to a step, and the step.
func (p *simplePicker) way(step int) (out []int) {
	for ; step >= 0; step = p.by[p.steps[step].from] {
		out = append(out, step)
	}
	slices.Reverse(out)
	return out
}

// drop takes out each run whose pairs the others all have, from the last one on.
func (p *simplePicker) drop(runs []int, aloneOnly bool) (kept []int, steps int, has map[string]bool) {
	// in counts the runs with each pair.
	in, pairs := map[string]int{}, map[int]map[string]bool{}
	for _, r := range runs {
		pairs[r] = map[string]bool{}
		p.cover(pairs[r], r, aloneOnly)
		for q := range pairs[r] {
			in[q]++
		}
	}
	for _, r := range slices.Backward(runs) {
		needed := false
		for q := range pairs[r] {
			needed = needed || in[q] == 1
		}
		if needed {
			kept = append(kept, r)
			steps += len(p.way(r))
			continue
		}
		for q := range pairs[r] {
			in[q]--
		}
	}
	has = map[string]bool{}
	for q := range in {
		has[q] = true
	}
	slices.Reverse(kept)
	return kept, steps, has
}

func (p *simplePicker) cover(has map[string]bool, run int, aloneOnly bool) {
	for _, s := range p.way(run) {
		for q, alone := range p.steps[s].pairs {
			if alone || !aloneOnly {
				has[q] = true
			}
		}
	}
}

// pick returns the runs for a limit, how many steps they have, and how many pairs are missing. ok is false if not even the facts alone fit.
func (p *simplePicker) pick(limit int) (runs []int, steps, missing int, ok bool) {
	all, alone := map[int]bool{}, map[int]bool{}
	for q, s := range p.first {
		all[s] = true
		if p.steps[s].pairs[q] {
			alone[s] = true
		}
	}
	runs, steps, _ = p.drop(slices.Sorted(maps.Keys(all)), false)
	if steps <= limit {
		return runs, steps, 0, true
	}
	runs, steps, _ = p.drop(slices.Sorted(maps.Keys(alone)), true)
	if steps > limit {
		return nil, steps, 0, false
	}
	has := map[string]bool{}
	for _, r := range runs {
		p.cover(has, r, false)
		delete(all, r)
	}
	rest := slices.SortedFunc(maps.Keys(all), func(a, b int) int { return cmp.Compare(mixed(p.steps[a].at), mixed(p.steps[b].at)) })
	for {
		before := len(runs)
		for _, r := range rest {
			with := maps.Clone(has)
			p.cover(with, r, false)
			if len(with) == len(has) || steps+len(p.way(r)) > limit {
				continue
			}
			has, runs, steps = with, append(runs, r), steps+len(p.way(r))
		}
		if len(runs) == before {
			break
		}
		// Without some runs, there can be room for others.
		slices.Sort(runs)
		runs, steps, _ = p.drop(runs, false)
	}
	slices.Sort(runs)
	runs, steps, has = p.drop(runs, false)
	return runs, steps, len(p.first) - len(has), true
}

func pickerOf(t *testing.T, g *check.Graph) *picker {
	t.Helper()
	p, err := newPicker(never, g, g.Vars)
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
		simple := newSimplePicker(g)
		_, full, _, _ := simple.pick(1 << 30)
		for _, limit := range []int{1 << 30, full, full - 1, full * 3 / 4, full / 2, full / 4} {
			if limit <= 0 {
				continue
			}
			want, steps, missing, ok := simple.pick(limit)
			for _, workers := range []int{1, 5} {
				before := runtime.GOMAXPROCS(workers)
				got, err := pickerOf(t, g).pick(limit, "MaxSteps")
				runtime.GOMAXPROCS(before)
				if lack := (*stepsError)(nil); errors.As(err, &lack) {
					if ok || !lack.Few || lack.Need != steps {
						t.Fatalf("seed %d, limit %d: got %v, want %v and %d steps", seed, limit, err, ok, steps)
					}
					few++
					continue
				}
				if err != nil || !ok {
					t.Fatalf("seed %d, limit %d: got %v, want %v", seed, limit, err, ok)
				}
				at := []place{}
				for _, r := range want {
					at = append(at, simple.steps[r].at)
				}
				if !slices.Equal(got.runs, at) || got.steps != steps || got.steps > limit {
					t.Fatalf("seed %d, limit %d, %d workers: got %v with %d steps, want %v with %d", seed, limit, workers, got.runs, got.steps, at, steps)
				}
				if wantPart := percent(missing, len(simple.first)); (got.lack != nil) != (missing > 0) || got.lack != nil && (got.lack.Part != wantPart || got.lack.Need != full) {
					t.Fatalf("seed %d, limit %d: got %+v, want %s missing, and room for all with %d", seed, limit, got.lack, wantPart, full)
				}
				if got.lack != nil {
					limited++
				}
				for i, r := range got.runs {
					var states, calls []uint32
					for _, s := range simple.way(want[i]) {
						states, calls = append(states, simple.steps[s].to), append(calls, simple.steps[s].call)
					}
					if h := pickerOf(t, g).run(r); !slices.Equal(h.states, append([]uint32{0}, states...)) || !slices.Equal(h.calls, calls) {
						t.Fatalf("seed %d: the run to %v is %v, want the states %v and the calls %v", seed, r, h, states, calls)
					}
				}
				runs += len(got.runs)
			}
		}
	}
	t.Logf("%d runs; %d times a pair was missing, and %d times a fact alone", runs, limited, few)
	if runs < 1000 || limited < 100 || few < 20 {
		t.Error("too few of them")
	}
}

// shop is a module without a variable kind. The tests put mutants above LINE.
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
		o := Options{File: "main.qnt", Read: func(string) ([]byte, error) { return []byte(text), nil }}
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
			h := picker.run(at)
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

// longPairs is longHistories without the variable kind.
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

// TestDefaultLimit checks that too many steps are an error, unless the user has set the limit, also to the same number.
func TestDefaultLimit(t *testing.T) {
	make := func(n, limit int) (*Data, error) {
		return Make(t.Context(), Options{File: "main.qnt", Histories: true, MaxSteps: limit, Read: func(string) ([]byte, error) { return []byte(longPairs(n)), nil }})
	}
	// The ways to stop are 1 + 2 + ... + n + 1 steps long, and that with the last n has all others with go in it.
	if d, err := make(445, 0); err != nil || len(d.Notes) != 0 || !strings.HasPrefix(d.Summary, "446 histories with 99681 steps, ") {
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
	// This has 32 million steps.
	if _, err := make(8000, 0); err == nil || !strings.Contains(err.Error(), "need 32012001 steps") {
		t.Errorf("got %v", err)
	}

	// Here, only pairs do not fit.
	grid := func(n, limit int) (*Data, error) {
		text := fmt.Sprintf(`module main {
  var a: int
  var b: int
  action right = all { a < %d, a' = a + 1, b' = b }
  action up = all { b < %d, a' = a, b' = b + 1 }
  action historyInit = all { a' = 0, b' = 0 }
  action historyStep = any { right, up }
}`, n, n)
		return Make(t.Context(), Options{File: "main.qnt", Histories: true, MaxSteps: limit, Read: func(string) ([]byte, error) { return []byte(text), nil }})
	}
	const lack = "34% of the pairs of facts do not fit into 100000 steps."
	if _, err := grid(70, 0); err == nil || !strings.HasPrefix(err.Error(), lack+" Set MaxSteps to 348040 to have all of them, or to 100000 to accept this.\nMost facts come from a (71), b (71).") {
		t.Errorf("got %v", err)
	}
	if d, err := grid(70, defaultMaxSteps); err != nil || !slices.Equal(d.Notes, []string{lack + " 348040 have room for all of them"}) {
		t.Errorf("got the notes %v, %v", d.Notes, err)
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
