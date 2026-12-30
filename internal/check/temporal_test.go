package check

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/temporal"
	temporalsearch "github.com/ymmt2005/goint/internal/temporal/search"
)

// temporalProgram compiles the module main of a text with temporal properties.
func temporalProgram(t *testing.T, src string, properties ...string) *core.Program {
	t.Helper()
	p, main, err := specgen.Load(map[string]string{"main.qnt": src})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Temporal(p, main, []string{"init", "step"}, nil, properties)
	if err != nil {
		t.Fatal(err)
	}
	return program
}

// behavior writes a trace in short: the values of each state, and before it what led there.
func behavior(t *Trace) string {
	step := func(es []exec.Event) string {
		if es == nil {
			return "-> "
		}
		var out []string
		for _, e := range es {
			out = append(out, e.String())
		}
		return "-" + strings.Join(out, ", ") + "-> "
	}
	var b strings.Builder
	for i, s := range t.States {
		if i > 0 {
			b.WriteString(" " + step(t.Steps[i]))
		}
		fmt.Fprint(&b, s)
	}
	if t.Loop != nil {
		fmt.Fprintf(&b, " %sstate %d", step(t.Loop.Step), t.Loop.Back)
	}
	return b.String()
}

// said writes an answer in short.
func said(a *Answer) string {
	switch {
	case a == nil:
		return "none"
	case a.Mistake != nil:
		at := ""
		if m := (*exec.Mistake)(nil); errors.As(a.Mistake, &m) {
			at = fmt.Sprintf("%s %s ", place(m.Pos), m.Err.Code)
			if len(m.Done) > 0 {
				at += fmt.Sprintf("after %v ", m.Done)
			}
		} else {
			at = a.Mistake.Err.Error() + " "
		}
		return fmt.Sprintf("condition %d: %s%s", a.Mistake.Property, at, behavior(a.Mistake.Trace))
	case a.Violated != nil:
		return "violated " + behavior(a.Violated)
	case a.Unfair != nil:
		return "holds, unfair " + behavior(a.Unfair)
	case a.Unclear:
		return "holds, unclear"
	}
	return "holds"
}

// counters has a counter that can stop, and a second one that needs the first one.
const counters = `module main {
  action risky(l) = all { l[x] > 0, x' = 1 }
  var x: int
  var m: int -> int
  action init = any { all { x' = 1, m' = Map() }, all { x' = 0, m' = Map() } }
  action up = all { x < 3, x' = x + 1, m' = m }
  action reset(i) = all { x == 3, x' = i, m' = m }
  action note = all { x == 2, m.keys().size() == 0, x' = x, m' = m.put(x, 7) }
  action step = any { up, reset(0), note }
  action forbidden = all { x == 2, x' = 9, m' = m }
  val vars = (x, m)  val twice = 2 * x
  temporal fair = weakFair(up, vars) and weakFair(reset(0), vars)
`

// TestTemporalTraces compares behaviors that break a property, and the reports about fairness.
func TestTemporalTraces(t *testing.T) {
	for _, c := range []struct{ property, violated, unfair string }{
		{property: "always(x <= 3)"},
		{property: "fair implies always(eventually(x == 0))"},
		// Nothing happens at the end, although the step could go on.
		{property: "eventually(x == 3)", violated: "[0 Map()] -> state 0"},
		{property: "x == 1 leadsTo x == 0", violated: "[1 Map()] -> state 0"},
		{property: "fair implies eventually(m.keys().contains(2))", violated: "[0 Map()] -up-> [1 Map()] -up-> [2 Map()] -up-> [3 Map()] -reset(i = 0)-> state 0"},
		{property: "always((next(x) >= x).orKeep(x))", violated: "[1 Map()] -up-> [2 Map()] -up-> [3 Map()] -reset(i = 0)-> [0 Map()] -> state 3"},
		{property: "weakFair(forbidden, vars) implies always(x < 9)"},
		// The step cannot do what a fair behavior must do.
		{property: "weakFair(all { m.keys().size() == 1, x' = 9 }, x) and fair implies always(x < 9)", unfair: "[1 Map()] -up-> [2 Map()] -note-> [2 Map(2 -> 7)]"},
		{property: "strongFair(reset(5), vars) and fair implies always(x < 9)", unfair: "[0 Map()]"},
		{property: "Set(0, 1).forall(i => weakFair(reset(i), vars)) implies (weakFair(all { x' = 9 }, x) implies x <= 1)", unfair: "[0 Map()]"},
		{property: "(fair implies always(x < 9)) and (weakFair(all { x == 2, m.keys().size() == 1, x' = 9 }, x) implies x <= 1)"},
		{property: "weakFair(all { x' = 9 }, x) implies always(x < 9)", unfair: "[0 Map()]"},
		// Each of the two can be met, but not both.
		{property: "strongFair(reset(5), vars) implies (fair implies always(x < 9))", unfair: "[0 Map()]"},
		// The value of a definition is another one in the next state.
		{property: "always((next(twice) == twice + 2 or next(twice) == twice - 6).orKeep(x))"},
		{property: "Set(0, 1).forall(a => Set(0, 1).forall(b => Set(0, 1).forall(c => Set(0, 1).exists(d => always(a + b + c < 9 and d == 0)))))"},
		// Fairness is the same everywhere, so an always around it changes nothing.
		{property: "always(weakFair(all { x' = 9 }, x) implies x < 9)", unfair: "[0 Map()]"},
		{property: "weakFair(all { x' = 9 }, x) leadsTo x < 9", unfair: "[0 Map()]"},
		{property: "eventually(fair implies always(strongFair(reset(5), vars) implies x < 9))", unfair: "[0 Map()]"},
		// This assumes nothing.
		{property: "weakFair(all { x' = 9 }, x) or x <= 1"},
	} {
		p := temporalProgram(t, counters+"temporal property = "+c.property+"\n}", "property")
		for _, o := range []Options{{Workers: 1}, {Workers: 7}, {Workers: 3, off: exec.All}} {
			o.Temporal = []int{2}
			r, err := Run(t.Context(), p, o)
			if err != nil {
				t.Errorf("%s: %v", c.property, err)
				continue
			}
			want := "holds"
			if c.violated != "" {
				want = "violated " + c.violated
			} else if c.unfair != "" {
				want = "holds, unfair " + c.unfair
			}
			if got := said(r.Temporal[2]); got != want || !r.Complete {
				t.Errorf("%s: %s, want %s", c.property, got, want)
			}
		}
	}
}

// TestTemporalMistakes has properties with a part that has no value somewhere.
func TestTemporalMistakes(t *testing.T) {
	for property, want := range map[string]string{
		// The right side is evaluated alone, and in all states.
		"m.keys().contains(2) leadsTo m.get(2) == 7":         "13:50 QNT507 [1 Map()]",
		"always(m.keys().contains(2) implies m.get(2) == 7)": "",
		// This is about one step.
		"always((next(x) >= 0 and [4, 5, 6][x] > 0).orKeep(x))":               "13:46 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()] -reset(i = 0)-> [0 Map()]",
		"always((next([4, 5, 6][x]) > 0).orKeep(x))":                          "13:34 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()]",
		"weakFair(all { [4, 5, 6][x] > 0, x' = 8 }, x) implies always(x < 9)": "13:36 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()]",
		"always(enabled(all { x' = [4, 5, 6][x] }))":                          "13:47 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()]",
		"strongFair(any { all { [1, 1, 1][x] == 2, x' = 1 }, x' = x }, x)":    "13:44 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()]",
		// The step does not take these actions.
		"always(enabled(risky([4, 5, 6])))":                                                          "2:27 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()]",
		"weakFair(risky([4, 5, 6]), x) implies x == 1":                                               "2:27 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()]",
		"Set(4, 5).map(i => [1][i]).forall(i => always(x < i))":                                      "13:40 QNT510 ",
		"Int.forall(i => always(x < 9 + i * i))":                                                     "13:21 QNT501 ",
		"0.to(2).forall(i => 0.to(99).forall(k => 0.to(99).forall(j => always(x < 9 + i + j + k))))": "the temporal property is too large: with all quantifiers written out, it has more than 10000 parts ",
		// Elements need memory as well, also if there is nothing in the end.
		"0.to(999).forall(i => 0.to(999).forall(j => Set().forall(l => always(x == l))))": "the temporal property is too large: with all quantifiers written out, it has more than 10000 parts ",
		"0.to(999).forall(i => always(x < 9 + i))":                                        "",
		"0.to(1000).forall(i => always(x < 9 + i))":                                       "13:21 QNT501 ",
	} {
		p := temporalProgram(t, counters+"temporal property = "+property+"\n}", "property")
		for _, workers := range []int{1, 5} {
			r, err := Run(t.Context(), p, Options{Temporal: []int{2}, Workers: workers})
			if err != nil {
				t.Fatal(err)
			}
			if want == "" && said(r.Temporal[2]) != "holds" && r.Temporal[2].Violated == nil || want != "" && said(r.Temporal[2]) != "condition 2: "+want {
				t.Errorf("%s: got %q, want %q", property, said(r.Temporal[2]), want)
			}
		}
	}
}

// TestTemporalLimits checks that there is no answer after a limit, and that everything stops soon.
func TestTemporalLimits(t *testing.T) {
	const src = `module main {
  var x: int
  action init = x' = 0
  action step = { nondet i = 0.to(9).oneOf()  x' = (x * 10 + i) % 100000 }
  temporal false_one = weakFair(step, x) implies eventually(x == 99999)
  temporal true_one = always(eventually(x == 99999)) implies always(eventually(x == 99999 or x == 5))
}`
	p := temporalProgram(t, src, "false_one", "true_one")
	both := []int{2, 3}
	r, err := Run(t.Context(), p, Options{Temporal: both})
	if err != nil || !r.Complete || said(r.Temporal[2]) == "holds" || r.Temporal[2].Violated == nil || said(r.Temporal[3]) != "holds" {
		t.Fatalf("%+v, %v", r, err)
	}
	for name, o := range map[string]Options{
		"states": {Temporal: both, MaxStates: 50000}, "steps": {Temporal: both, MaxSteps: 2}, "heap": {Temporal: both, MaxHeap: 1},
	} {
		r, err := Run(t.Context(), p, o)
		if err != nil || r.Complete || r.Limit == NoLimit || len(r.Temporal) > 0 {
			t.Errorf("%s: %+v, %v", name, r, err)
		}
	}
	// The context ends at any time.
	start := time.Now()
	if _, err := Run(t.Context(), p, Options{Temporal: both}); err != nil {
		t.Fatal(err)
	}
	all := time.Since(start)
	for i := range 10 {
		ctx, cancel := context.WithTimeout(t.Context(), all*time.Duration(i)/10)
		start := time.Now()
		r, err := Run(ctx, p, Options{Temporal: both})
		if err != nil && !errors.Is(err, context.DeadlineExceeded) || err == nil && (!r.Complete || r.Temporal[2].Violated == nil || said(r.Temporal[3]) != "holds") {
			t.Errorf("%+v, %v", r, err)
		}
		if d := time.Since(start) - all*time.Duration(i)/10; d > 5*time.Second {
			t.Errorf("it took %v to stop", d)
		}
		cancel()
	}
}

// TestTemporalSeveral checks that each property has an answer of its own, whatever happens with the others.
func TestTemporalSeveral(t *testing.T) {
	src := counters + `
  temporal wrong = always([4, 5, 6][x] > 0)
  temporal wrong_too = eventually([4][x] > 9)
  temporal large = 0.to(100).forall(i => 0.to(100).forall(j => always(x < 9 + i + j)))
  temporal holds = always(x <= 3)
  temporal broken = always(x <= 2)
}`
	want := map[string]string{
		"wrong":     "condition %d: 14:27 QNT510 [1 Map()] -up-> [2 Map()] -up-> [3 Map()]",
		"wrong_too": "condition %d: 15:35 QNT510 [1 Map()]",
		"large":     "condition %d: the temporal property is too large: with all quantifiers written out, it has more than 10000 parts ",
		"holds":     "holds",
		"broken":    "violated [1 Map()] -up-> [2 Map()] -up-> [3 Map()] -> state 2",
	}
	names := slices.Sorted(maps.Keys(want))
	for range names {
		names = append(names[1:], names[0])
		r, err := Run(t.Context(), temporalProgram(t, src, names...), Options{Temporal: []int{2, 3, 4, 5, 6}})
		if err != nil || !r.Complete {
			t.Fatalf("%+v, %v", r, err)
		}
		for i, name := range names {
			w := want[name]
			if strings.Contains(w, "%d") {
				w = fmt.Sprintf(w, 2+i)
			}
			if got := said(r.Temporal[2+i]); got != w {
				t.Errorf("%s: %s, want %s", name, got, w)
			}
		}
	}
}

// TestTemporalTogether checks on random specs that a property has the same answer, with the same trace, alone and with others, and with any number of workers.
func TestTemporalTogether(t *testing.T) {
	seen := map[string]int{}
	for seed := range uint64(300) {
		r := rand.New(rand.NewPCG(seed, 5))
		var src strings.Builder
		src.WriteString("module main {\n  var x: int\n  var last: int\n  action init = all { x' = 0, last' = 0 }\n")
		// Nothing but a property reads last.
		var steps, names []string
		for i := range 3 + r.IntN(5) {
			name := fmt.Sprintf("a%d", i)
			fmt.Fprintf(&src, "  action %s = all { x == %d, x' = %d, last' = %d }\n", name, r.IntN(4), r.IntN(4), r.IntN(4))
			steps = append(steps, name)
		}
		fmt.Fprintf(&src, "  action step = any { %s }\n  val vars = (x, last)\n", strings.Join(steps, ", "))
		is := func() string {
			return []string{
				fmt.Sprintf("x == %d", r.IntN(4)), fmt.Sprintf("last == %d", r.IntN(4)), "[1, 2, 3][x] > last", "[2, 0, 1][last] == x", "Map(0 -> 1, 1 -> 0, 2 -> 1)" + ".get(last) != x", "x >= last",
			}[r.IntN(6)]
		}
		for i := range 4 {
			name := fmt.Sprintf("p%d", i)
			fmt.Fprintf(&src, "  temporal %s = %s\n", name, []string{
				fmt.Sprintf("always((%s and %s) implies %s)", is(), is(), is()),
				fmt.Sprintf("(%s) leadsTo (%s and %s)", is(), is(), is()),
				fmt.Sprintf("always((%s implies next(%s)).orKeep(vars))", is(), is()),
				fmt.Sprintf("weakFair(%s, vars) implies (%s) leadsTo (%s)", steps[r.IntN(len(steps))], is(), is()),
				fmt.Sprintf("(strongFair(all { %s, x' = %d }, x) and weakFair(step, vars)) implies eventually(%s)", is(), r.IntN(4), is()),
				fmt.Sprintf("always(%s) or eventually((%s).mustChange(x))", is(), is()),
			}[r.IntN(6)])
			names = append(names, name)
		}
		src.WriteString("}\n")
		all := []int{2, 3, 4, 5}
		p := temporalProgram(t, src.String(), names...)
		var want []string
		for _, c := range all {
			r, err := Run(t.Context(), p, Options{Temporal: []int{c}, Workers: 1})
			if err != nil {
				t.Fatalf("%v\n%s", err, &src)
			}
			want = append(want, said(r.Temporal[c]))
			seen[strings.Fields(want[c-2])[0]]++
			if r.Temporal[c].Unfair != nil {
				seen["unfair"]++
			}
		}
		for _, o := range []Options{{Workers: 1}, {Workers: 3}, {Workers: 2, off: exec.All, noSkip: true}} {
			o.Temporal = slices.Clone(all)
			r.Shuffle(len(all), func(i, j int) { o.Temporal[i], o.Temporal[j] = o.Temporal[j], o.Temporal[i] })
			r, err := Run(t.Context(), p, o)
			if err != nil {
				t.Fatalf("%v\n%s", err, &src)
			}
			for i, c := range all {
				if got := said(r.Temporal[c]); got != want[i] {
					t.Errorf("%s: alone %s, and with others %s\n%s", names[i], want[i], got, &src)
				}
			}
		}
	}
	t.Log(seen)
	if seen["holds"] < 50 || seen["violated"] < 50 || seen["condition"] < 50 || seen["unfair"] < 10 {
		t.Errorf("too few of some answers: %v", seen)
	}
}

// TestSetReadsState has a set that reads the state in a way that the check of the effects does not see, as in Quint.
func TestSetReadsState(t *testing.T) {
	p := temporalProgram(t, `module main {
  type Option = Some(int) | None
  var t: Option
  action init = t' = None
  action step = t' = Some(1)
  temporal property = (match t { | Some(_) => Set(1, 2) | None => Set(3) }).forall(i => always(t != Some(i)))
}`, "property")
	r, err := Run(t.Context(), p, Options{Temporal: []int{2}})
	if err != nil || !strings.HasPrefix(said(r.Temporal[2]), "condition 2: 6:24 QNT200 ") {
		t.Errorf("%s, %v", said(r.Temporal[2]), err)
	}
}

// TestManyFair has more fair actions than a machine word has bits.
func TestManyFair(t *testing.T) {
	p := temporalProgram(t, `module main {
  var x: int
  action init = x' = 0
  action step = x' = (x + 1) % 70
  temporal property = 0.to(69).forall(i => weakFair(all { x == i, x' = (x + 1) % 70 }, x)) implies always(eventually(x == 0))
  temporal broken = 0.to(68).forall(i => weakFair(all { x == i, x' = (x + 1) % 70 }, x)) implies always(eventually(x == 0))
  temporal never = 0.to(69).forall(i => strongFair(all { x == i, x' = if (i == 69) 3 else (x + 1) % 70 }, x)) implies always(eventually(x == 0))
}`, "property", "broken", "never")
	r, err := Run(t.Context(), p, Options{Temporal: []int{2, 3, 4}})
	if err != nil {
		t.Fatal(err)
	}
	if got := said(r.Temporal[2]); got != "holds" {
		t.Errorf("all are fair: %s", got)
	}
	// Without the last one, the behavior can stay in the last state.
	if got := said(r.Temporal[3]); !strings.HasPrefix(got, "violated ") || !strings.HasSuffix(got, "[69] -> state 69") {
		t.Errorf("all but the last one are fair: %s", got)
	}
	// No step does what the last one asks for, so nothing is fair.
	if got := said(r.Temporal[4]); got != "holds, unfair [0]" {
		t.Errorf("one is impossible: %s", got)
	}
}

// TestTemporalUnclear has a property that holds whatever it assumes. If its fairness is too large to look at, it holds all the same. This needs millions of different steps, so the test only says that it is so.
func TestTemporalUnclear(t *testing.T) {
	p := temporalProgram(t, counters+"temporal property = fair implies always(x <= 3)\n temporal broken = fair implies always(x <= 2)\n}", "property", "broken")
	for _, c := range []struct {
		err  error
		want string
	}{{nil, "holds"}, {fmt.Errorf("%w: it has many steps", temporal.ErrTooLarge), "holds, unclear"}} {
		_, r, err := runSearch(t.Context(), p, Options{Workers: 2, Temporal: []int{2, 3}}, func(s *search, r *Result) error {
			s.unfair = func(*temporal.Graph, *temporal.Formula, temporal.Stop) ([]uint32, error) { return nil, c.err }
			return s.temporal(t.Context(), r)
		})
		if err != nil || said(r.Temporal[2]) != c.want || !strings.HasPrefix(said(r.Temporal[3]), "violated ") {
			t.Errorf("%v: %v, %s, %s", c.err, err, said(r.Temporal[2]), said(r.Temporal[3]))
		}
	}
}

// TestFairnessNeedsTooMuch comes to the limit for the memory while it looks at the fairness of a property that holds. The other property still has to get its answer, unless goint checks all again without the others that share the memory.
func TestFairnessNeedsTooMuch(t *testing.T) {
	p := temporalProgram(t, counters+"temporal property = fair implies always(x <= 3)\n temporal broken = always(x <= 2)\n}", "property", "broken")
	for _, shared := range []bool{false, true} {
		for _, order := range [][]int{{2, 3}, {3, 2}} {
			_, r, err := runSearch(t.Context(), p, Options{Workers: 1, MaxHeap: 1 << 40, SharedHeap: shared, Temporal: order}, func(s *search, r *Result) error {
				s.unfair = func(_ *temporal.Graph, _ *temporal.Formula, stop temporal.Stop) ([]uint32, error) {
					s.heavy.Store(true)
					return nil, stop(0)
				}
				return s.temporal(t.Context(), r)
			})
			if err != nil {
				t.Fatal(err)
			}
			if a := r.Temporal[2]; said(a) != "holds, unclear" || a.Limit != HeapLimit {
				t.Errorf("shared %v, %v: %s, want that it holds, and that the limit kept goint from more", shared, order, said(a))
			}
			want, limit := "violated ", NoLimit
			if shared {
				limit = HeapLimit
				if order[0] == 2 {
					want = "none"
				}
			}
			if !strings.HasPrefix(said(r.Temporal[3]), want) || r.Limit != limit {
				t.Errorf("shared %v, %v: the other one is %s, and the limit %v, want %s and %v", shared, order, said(r.Temporal[3]), r.Limit, want, limit)
			}
		}
	}
}

// TestLimitInAPause does not have enough memory for two ways to search at once. This says nothing about a property, so everything must be as with enough memory, also if goint could check again without the others that share it.
func TestLimitInAPause(t *testing.T) {
	p := temporalProgram(t, `module main {
  pure val N = 12
  pure val T = 20
  pure val P = 0.to(N - 1)
  // This is who has the token, who is down (N is nobody), a clock, and whether no step is possible any more.
  var s: (int, int, int, bool)
  action init = s' = (0, N, 0, false)
  action step = any {
    all { not(s._4), s._3 > 0, s' = ((s._1 + 1) % N, s._2, 0, false) },
    all { not(s._4), s._1 != s._2, s' = (s._1, s._2, (s._3 + 1) % T, false) },
    all { not(s._4), s._2 == N, nondet p = P.oneOf() s' = (s._1, p, s._3, false) },
    all { s == (0, N, 1, false), s' = (0, N, 0, true) },
  }
  action out = all { s._4, s' = (1, N, 0, true) }
  def late(p) = s._1 == p and s._3 == T - 1 and not(s._4)
  def crash(p) = s._2 == p
  // The first way takes long. The assumed fairness is not possible, since step has no such action.
  temporal holds = and {
    weakFair(out, s),
    P.forall(p => 0.to(p - 1).forall(q => not(eventually(crash(p))) or not(eventually(crash(q))))),
    P.forall(p => late(p) leadsTo crash(p)),
  } implies (always(eventually(s._2 == N)) implies not(always(eventually(late(0)))))
}`, "holds")
	// two reports whether the search calls this in a pause of another one.
	two := func() bool {
		pc := make([]uintptr, 200)
		n := 0
		for frames := runtime.CallersFrames(pc[:runtime.Callers(1, pc)]); ; {
			at, more := frames.Next()
			if strings.HasSuffix(at.Function, "limits.search") {
				n++
			}
			if !more {
				return n > 1
			}
		}
	}
	for _, shared := range []bool{false, true} {
		t.Run(fmt.Sprint("shared ", shared), func(t *testing.T) {
			t.Parallel()
			limits := 0
			_, r, err := runSearch(t.Context(), p, Options{Workers: 1, MaxHeap: 1 << 40, SharedHeap: shared, Temporal: []int{2}}, func(s *search, r *Result) error {
				broken := s.broken
				s.broken = func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again temporalsearch.Again) (*temporal.Loop, error) {
					full := false
					loop, err := broken(g, f, func(bytes int) error {
						// There are no more pauses after the first limit.
						if !full && two() {
							full = true
							limits++
							s.heavy.Store(true)
						}
						return stop(bytes)
					}, again)
					// The watch can still see this memory after the answer.
					s.heavy.Store(true)
					return loop, err
				}
				return s.temporal(t.Context(), r)
			})
			if err != nil {
				t.Fatal(err)
			}
			if got := said(r.Temporal[2]); !strings.HasPrefix(got, "holds, unfair ") {
				t.Errorf("%s, want that it holds with an impossible fairness", got)
			}
			if limits != 1 || r.Limit != NoLimit {
				t.Errorf("%d limits in pauses, want one, and the limit %v", limits, r.Limit)
			}
		})
	}
}

// TestUnclearAndUnfair has two assumptions, and only the first of them is too large. goint still has to look at the other one.
func TestUnclearAndUnfair(t *testing.T) {
	p := temporalProgram(t, counters+"temporal property = (fair implies always(x <= 3)) and (weakFair(note, vars) implies always(x >= 0))\n}", "property")
	_, r, err := runSearch(t.Context(), p, Options{Workers: 2, Temporal: []int{2}}, func(s *search, r *Result) error {
		calls := 0
		s.unfair = func(*temporal.Graph, *temporal.Formula, temporal.Stop) ([]uint32, error) {
			if calls++; calls == 1 {
				return nil, temporal.ErrTooLarge
			}
			return []uint32{0}, nil
		}
		return s.temporal(t.Context(), r)
	})
	if err != nil || !strings.HasPrefix(said(r.Temporal[2]), "holds, unfair ") {
		t.Errorf("%v, %s", err, said(r.Temporal[2]))
	}
}

// TestLimitsOfTurns gives the search of one property a list of ends for its turns. A limit must not end the next turn, and nothing of this may be of matter for the other property.
func TestLimitsOfTurns(t *testing.T) {
	p := temporalProgram(t, counters+"temporal some = always(x <= 3)\ntemporal other = always(x <= 2)\n}", "some", "other")
	tooLarge, second, broken := fmt.Errorf("%w: a test", temporal.ErrTooLarge), fmt.Errorf("%w: another one", temporal.ErrTooLarge), errors.New("broken")
	type end func(s *search, cancel func(), stop temporal.Stop) error
	fails := func(err error) end { return func(*search, func(), temporal.Stop) error { return err } }
	full := func(s *search, _ func(), stop temporal.Stop) error { s.heavy.Store(true); return stop(0) }
	// The memory comes to its limit, but the search ends for another reason before it asks.
	fullToo := func(s *search, _ func(), _ temporal.Stop) error { s.heavy.Store(true); return tooLarge }
	// pause comes to the limit in a pause of another way, so no way is out.
	type inPause struct{ error }
	pause := func(s *search, _ func(), stop temporal.Stop) error { s.heavy.Store(true); return inPause{stop(0)} }
	canceled := func(_ *search, cancel func(), stop temporal.Stop) error {
		cancel()
		for stop(0) == nil {
			runtime.Gosched()
		}
		return stop(0)
	}
	for _, c := range []struct {
		name string
		ends []end
		// turns is how many of them there are until the end.
		turns int
		// want is the mistake of the property, and limit is that of the result. err is the error of all.
		want  error
		limit Limit
		err   error
	}{
		{"an answer after all limits", []end{fails(tooLarge), full, fullToo, full, fails(tooLarge), nil}, 6, nil, NoLimit, nil},
		{"too large", []end{fails(tooLarge), fails(second)}, 2, tooLarge, NoLimit, nil},
		{"too large, and the memory is full just then", []end{fullToo, fullToo}, 2, tooLarge, NoLimit, nil},
		{"full", []end{full, full}, 2, nil, HeapLimit, nil},
		{"full, and too large", []end{full, fails(tooLarge)}, 2, nil, HeapLimit, nil},
		{"too large, and full", []end{fails(tooLarge), full, fails(tooLarge)}, 3, nil, HeapLimit, nil},
		{"full in a pause, and an answer", []end{pause, nil}, 2, nil, NoLimit, nil},
		{"full in a pause, and too large", []end{pause, fails(tooLarge)}, 2, tooLarge, NoLimit, nil},
		{"full in a pause, and full", []end{pause, full}, 2, nil, HeapLimit, nil},
		{"full in a pause, and an answer, and shared", []end{pause, nil}, 2, nil, NoLimit, nil},
		{"full in a pause, and too large, and shared", []end{pause, fails(tooLarge)}, 2, tooLarge, NoLimit, nil},
		{"broken in a pause", []end{func(*search, func(), temporal.Stop) error { return inPause{broken} }, nil}, 1, broken, NoLimit, nil},
		{"broken", []end{fails(broken), nil}, 1, broken, NoLimit, nil},
		{"too large, and broken", []end{fails(tooLarge), fails(broken), nil}, 2, broken, NoLimit, nil},
		{"full, and broken", []end{full, fails(broken), nil}, 2, broken, NoLimit, nil},
		// The next call has the memory alone, so this one must not waste time on other ways.
		{"full, and shared", []end{full, nil}, 1, nil, HeapLimit, nil},
		{"too large, and full, and shared", []end{fails(tooLarge), full, nil}, 2, nil, HeapLimit, nil},
		{"canceled", []end{canceled, nil}, 1, nil, NoLimit, context.Canceled},
		{"full, and canceled", []end{full, canceled, nil}, 2, nil, NoLimit, context.Canceled},
	} {
		for _, order := range [][]int{{2, 3}, {3, 2}} {
			t.Run(fmt.Sprint(c.name, order), func(t *testing.T) {
				ctx, cancel := context.WithCancel(t.Context())
				defer cancel()
				property, turns := 0, 0
				shared := strings.HasSuffix(c.name, "shared")
				other := "violated "
				if shared && c.limit == HeapLimit && order[0] == 2 {
					other = "none"
				}
				_, r, err := runSearch(ctx, p, Options{Workers: 1, MaxHeap: 1 << 40, SharedHeap: shared, Temporal: order}, func(s *search, r *Result) error {
					decide := s.broken
					s.broken = func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again temporalsearch.Again) (*temporal.Loop, error) {
						if property++; order[property-1] != 2 {
							return decide(g, f, stop, again)
						}
						var first error
						for _, end := range c.ends {
							if err := stop(0); err != nil {
								t.Errorf("turn %d cannot begin: %v", turns, err)
							}
							turns++
							if end == nil {
								return nil, nil
							}
							err := end(s, cancel, stop)
							way, paused := err.(inPause)
							if paused {
								err = way.error
							} else if first == nil {
								first = err
							}
							if !again(err, !paused) {
								return nil, err
							}
						}
						return nil, first
					}
					return s.temporal(ctx, r)
				})
				if turns != c.turns {
					t.Errorf("%d turns, want %d", turns, c.turns)
				}
				if !errors.Is(err, c.err) || (err == nil) != (c.err == nil) {
					t.Fatalf("error %v, want %v", err, c.err)
				}
				if c.err != nil {
					return
				}
				if r.Limit != c.limit || !r.Complete || !strings.HasPrefix(said(r.Temporal[3]), other) {
					t.Errorf("the limit is %v, want %v, and the other property is %s", r.Limit, c.limit, said(r.Temporal[3]))
				}
				switch a := r.Temporal[2]; {
				case c.limit != NoLimit:
					if a != nil {
						t.Errorf("%+v, want no answer", a)
					}
				case c.want != nil:
					if a == nil || a.Mistake == nil || !errors.Is(a.Mistake.Err, c.want) {
						t.Errorf("%+v, want the mistake %v", a, c.want)
					}
				case said(a) != "holds":
					t.Errorf("%s, want that it holds", said(a))
				}
			})
		}
	}
}

// TestFollowStops checks that follow ends with the context before it looks at a state, since a behavior can have millions of them. A limit on the memory does not end it, since it shows what goint knows.
func TestFollowStops(t *testing.T) {
	p := temporalProgram(t, counters+"temporal p = always(x <= 3)\n}", "p")
	_, _, err := runSearch(t.Context(), p, Options{Workers: 2, Temporal: []int{2}}, func(s *search, r *Result) error {
		g, err := s.graph(t.Context())
		if err != nil {
			return err
		}
		s.heavy.Store(true)
		if trace, err := s.follow(g, []uint32{0}, nil); trace == nil || err != nil {
			t.Errorf("at the limit: %v, %v", trace, err)
		}
		s.stop.Store(true)
		defer s.stop.Store(false)
		if trace, err := s.follow(g, []uint32{0}, nil); trace != nil || !errors.Is(err, exec.ErrStopped) {
			t.Errorf("without the context: %v, %v", trace, err)
		}
		return nil
	})
	if err != nil {
		t.Error(err)
	}
}

// TestLimitAtAnyMoment has a limit that comes at each moment at which goint can notice it while it decides temporal properties, with each of the properties first and last. All answers so far must stay, with their traces, also if goint has not yet written the trace.
func TestLimitAtAnyMoment(t *testing.T) {
	names := []string{"violated", "inState", "inStep", "inFairness", "unfair", "holds", "last", "fairToo", "several"}
	p := temporalProgram(t, counters+`
  temporal violated = always(x <= 2)
  temporal inState = always([4, 5, 6][x] > 0)
  temporal inStep = always(([4, 5, 6][x] + next(x) > 0).orKeep(vars))
  temporal inFairness = weakFair(all { [4, 5, 6][x] > 0, x' = 1 }, x) implies always(x <= 3)
  temporal unfair = weakFair(all { x >= 0, x' = 9 }, x) implies always(x <= 3)
  temporal holds = fair implies always(x <= 3)
  temporal last = always(eventually(x == 3))
  temporal fairToo = fair implies always(x >= 0)
  temporal several = and { fair implies always(x >= 0), weakFair(all { x >= 0, x' = 9 }, x) implies always(x <= 3), strongFair(step, vars) implies always(x >= 0) }
}`, names...)
	var orders [][]int
	for first := range names {
		var up, down []int
		for i := range names {
			up = append(up, (first+i)%len(names)+2)
			down = append(down, (first+len(names)-i)%len(names)+2)
		}
		orders = append(orders, up, down)
	}
	for _, order := range orders {
		t.Run(names[order[0]-2]+" "+names[order[1]-2], func(t *testing.T) {
			t.Parallel()
			limitAtAnyMoment(t, p, order, names)
		})
	}
}

func limitAtAnyMoment(t *testing.T, p *core.Program, order []int, names []string) {
	o := Options{Workers: 1, MaxHeap: 1 << 40, Temporal: order}
	// run sets the limit at the question with this number, and it stays until the search for the property gives up, however often that begins again. With once, it only comes to one question, and turn says that this was in such a search. Each answer of the search counts as one, too, since the limit can also come after the last question.
	run := func(limit int, once bool) (r *Result, asked int, turn bool) {
		violations, proofs := 0, 0
		deciding, over := false, false
		_, r, err := runSearch(t.Context(), p, o, func(s *search, r *Result) error {
			s.ask = func(int) {
				if s.unwatch == nil {
					t.Error("nothing watches the memory")
				}
				if asked++; asked == limit {
					over, turn = deciding && !once, deciding
					s.heavy.Store(true)
				}
				if over {
					s.heavy.Store(true)
				}
			}
			defer func() { s.ask = nil }()
			first, broken, unfair := false, s.broken, s.unfair
			s.broken = func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, again temporalsearch.Again) (*temporal.Loop, error) {
				first = true
				deciding = true
				loop, err := broken(g, f, stop, again)
				deciding, over = false, false
				s.ask(0)
				if loop != nil {
					violations++
				} else if err == nil {
					proofs++
				}
				return loop, err
			}
			s.unfair = func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop) ([]uint32, error) {
				// The first question asks more often, as with a large graph. The others are so small that they never ask.
				if !first {
					stop = func(int) error { return nil }
				}
				first = false
				if err := stop(0); err != nil {
					return nil, err
				}
				defer s.ask(0)
				return unfair(g, f, stop)
			}
			return s.temporal(t.Context(), r)
		})
		if err != nil {
			t.Fatalf("a limit at question %d: %v", limit, err)
		}
		for _, a := range r.Temporal {
			if a.Violated != nil {
				violations--
			} else if a.Mistake == nil {
				proofs--
			}
		}
		if violations != 0 || proofs != 0 {
			t.Errorf("a limit at question %d: goint loses %d violations and %d proofs that it has found", limit, violations, proofs)
		}
		return r, asked, turn
	}
	full, questions, _ := run(0, false)
	lost, unclear, none, turns := map[string]bool{}, map[string]bool{}, false, 0
	for limit := 1; limit <= questions; limit++ {
		if r, _, turn := run(limit, true); turn {
			turns++
			for _, c := range order {
				if a := r.Temporal[c]; a == nil || said(a) != said(full.Temporal[c]) || r.Limit != NoLimit {
					t.Errorf("only question %d: %s is %s, want %s", limit, names[c-2], said(a), said(full.Temporal[c]))
				}
			}
		}
		r, _, _ := run(limit, false)
		n := len(r.Temporal)
		// A limit in a question about the fairness ends only this question.
		if !r.Complete || (r.Limit == NoLimit) != (n == len(names)) {
			t.Errorf("question %d: %+v", limit, r)
		}
		if n == 0 {
			// The limit came before the first property.
			none = true
			continue
		}
		without := 0
		for _, c := range order {
			a := r.Temporal[c]
			if a == nil {
				lost[names[c-2]] = true
				continue
			}
			if a.Unclear {
				without++
				unclear[names[c-2]] = true
				if a.Limit != HeapLimit || said(a) != "holds, unclear" || !strings.HasPrefix(said(full.Temporal[c]), "holds") {
					t.Errorf("question %d: %s is %+v", limit, names[c-2], a)
				}
			} else if got, want := said(a), said(full.Temporal[c]); got != want || a.Limit != NoLimit {
				t.Errorf("question %d of %d: %s is %s, want %s", limit, questions, names[c-2], got, want)
			}
		}
		// The other properties have their answers.
		if without+len(names)-n > 1 {
			t.Errorf("question %d: %d properties have no answer about the fairness, and %d have no answer", limit, without, len(names)-n)
		}
	}
	for _, name := range []string{"unfair", "several"} {
		if is := said(full.Temporal[slices.Index(names, name)+2]); !strings.HasPrefix(is, "holds, unfair") {
			t.Errorf("%s is %s", name, is)
		}
	}
	if turns == 0 {
		t.Error("no limit came while goint decided a property")
	}
	if len(unclear) == 0 {
		t.Error("no limit came while goint looked at the fairness")
	}
	if !none {
		t.Error("no limit came before the first property")
	}
	for _, name := range names {
		if !lost[name] {
			t.Errorf("no limit came while goint decided %s", name)
		}
	}
}

// TestRoomForGraph checks that goint asks before it allocates blocks for all states.
func TestRoomForGraph(t *testing.T) {
	p := temporalProgram(t, counters+"temporal p = always(x <= 3)\n}", "p")
	_, r, err := runSearch(t.Context(), p, Options{Workers: 1}, func(s *search, _ *Result) error {
		all, err := s.graph(t.Context())
		if err != nil {
			t.Fatal(err)
		}
		property, err := expand(s.workers[0].Worker, 2, p.Conditions[2].Formula)
		if err != nil {
			t.Fatal(err)
		}
		s.o.MaxHeap = 1
		if g, _, err := s.observe(t.Context(), all, property); g != nil || err != errFull {
			t.Errorf("observe: %v, %v", g, err)
		}
		if err := s.resume(t.Context()); err != nil {
			t.Fatal(err)
		}
		g, err := s.graph(t.Context())
		if g != nil {
			t.Error("there is a graph")
		}
		return err
	})
	if err != nil || !r.Complete || r.Limit != HeapLimit {
		t.Errorf("%+v, %v", r, err)
	}
}

// TestRoomAsked checks that goint asks for the blocks with something for each state or each initial state with their real size. Small blocks do not count, so there are many states.
func TestRoomAsked(t *testing.T) {
	p := temporalProgram(t, `module main {
  var x: int
  action init = { nondet n = 1.to(300000).oneOf()  x' = n }
  action step = x' = if (x <= 300000) x + 300000 else x
  temporal p = always(x > 0)
}`, "p")
	sizes := map[int]int{}
	_, r, err := runSearch(t.Context(), p, Options{Workers: 1, Temporal: []int{2}}, func(s *search, r *Result) error {
		s.ask = func(bytes int) { sizes[bytes]++ }
		defer func() { s.ask = nil }()
		return s.temporal(t.Context(), r)
	})
	if err != nil || r.States != 600_000 {
		t.Fatalf("%+v, %v", r, err)
	}
	for what, size := range map[string]int{"the keys and numbers of all states": 600_000 * (8 + 4), "a number for each state": 600_000 * 4, "the initial states": 300_000 * 4} {
		if sizes[size] == 0 {
			t.Errorf("no question for %s, %d bytes: %v", what, size, sizes)
		}
	}
}

// TestManyWays compares a state with many next states with one that has few, since goint looks for them in different ways.
func TestManyWays(t *testing.T) {
	for _, n := range []int{manyNext - 3, manyNext - 1, manyNext, manyNext + 1, 3 * manyNext} {
		p := temporalProgram(t, fmt.Sprintf(`module main {
  var x: int
  var y: int
  var z: int
  action init = all { x' = 0, y' = 0, z' = 0 }
  action step = any {
    { nondet i = 1.to(%d).oneOf()  all { x == 0, x' = i + z, y' = (i + z) %% 3, z' = z } },
    all { x > 0, x' = 0, y' = 0, z' = 1 - z },
  }
  action go = all { x == 0, z == 1, x' = 4, y' = 1, z' = z }
  val vars = (x, y, z)
  temporal reaches = weakFair(go, vars) and strongFair(go, vars) implies always(eventually(x == 4))
  temporal other = weakFair(go, vars) and strongFair(go, vars) and weakFair(step, x) implies always(eventually(x == 4 and z == 1))
  temporal open = strongFair(all { x == 0, z == 0, x' = 4, z' = z }, (x, z)) and weakFair(step, x) implies always(eventually(x == 4 and z == 0))
  temporal never = strongFair(all { x == 0, x' = 4, y' = 2, z' = z }, x) and weakFair(step, x) implies always(x < 1000)
}`, n), "reaches", "other", "open", "never")
		r, err := Run(t.Context(), p, Options{Temporal: []int{2, 3, 4, 5}})
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for c := 2; c <= 5; c++ {
			got = append(got, strings.Fields(said(r.Temporal[c]))[0])
		}
		if want := []string{"violated", "holds", "holds", "holds,"}; !slices.Equal(got, want) {
			t.Errorf("%d: %q, want %q", n, got, want)
		}
	}
}

// TestTemporalMemory checks that the limit on the memory also counts while goint evaluates a property.
func TestTemporalMemory(t *testing.T) {
	p := temporalProgram(t, counters+"temporal property = always(x <= 3)\n}", "property")
	_, r, err := runSearch(t.Context(), p, Options{Workers: 2}, func(s *search, _ *Result) error {
		g, err := s.graph(t.Context())
		if err != nil {
			return err
		}
		property, err := expand(s.workers[0].Worker, 2, p.Conditions[2].Formula)
		if err != nil {
			return err
		}
		s.heavy.Store(true)
		_, _, err = s.observe(t.Context(), g, property)
		return err
	})
	if err != nil || !r.Complete || r.Limit != HeapLimit {
		t.Errorf("%+v, %v", r, err)
	}
}

// TestTemporalRoom has a property that needs one block of more memory than the limit. goint must not even ask the system for it, which could end the whole program.
func TestTemporalRoom(t *testing.T) {
	var assumed []string
	for i := range 14 {
		assumed = append(assumed, fmt.Sprintf("(old %% %d == 1 leadsTo old %% %d == 2)", 17+i, 17+i))
	}
	p := temporalProgram(t, `module main {
  var n: int
  var old: int
  action init = all { n' = 0, old' = 0 }
  action step = all { n < 32000, n' = n + 1, old' = (n + 1) % 97 }
  temporal small = always(n <= 32000)
  temporal large = `+strings.Join(assumed, " and ")+` implies always(n == 5 implies eventually(n == 32000))
}`, "small", "large")
	const most = 1 << 30
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	r, err := Run(t.Context(), p, Options{Temporal: []int{2, 3}, MaxHeap: most})
	runtime.ReadMemStats(&after)
	if err != nil || !r.Complete || r.Limit != HeapLimit || said(r.Temporal[2]) != "holds" || r.Temporal[3] != nil {
		t.Errorf("%+v, %v", r, err)
	}
	// This is what all turns of the search have allocated, one after the other. The block alone has more than twice the limit.
	if got := after.TotalAlloc - before.TotalAlloc; got > 2*most {
		t.Errorf("goint allocated %d MB", got>>20)
	}
}

// TestWithoutStays checks that a behavior stays the same but for the steps in which nothing happens.
func TestWithoutStays(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	// states returns the first states of a behavior, each of them once if the next one is the same.
	states := func(l *temporal.Loop) (out []uint32) {
		for i, n := 0, 0; n < 40; n++ {
			if s := l.States[i]; len(out) == 0 || out[len(out)-1] != s {
				out = append(out, s)
			}
			if i++; i == len(l.States) {
				i = l.Back
			}
		}
		return out[:min(len(out), 8)]
	}
	for range 100_000 {
		l := &temporal.Loop{}
		for range 1 + r.IntN(5) {
			l.States = append(l.States, r.Uint32N(3))
		}
		l.Back = r.IntN(len(l.States))
		got := withoutStays(l)
		if got.Back < 0 || got.Back >= len(got.States) || !slices.Equal(states(got), states(l)) {
			t.Fatalf("%v becomes %v", l, got)
		}
		for i, s := range got.States {
			next := got.Back
			if i+1 < len(got.States) {
				next = i + 1
			}
			if s == got.States[next] && next != i {
				t.Fatalf("%v becomes %v, which still stays in a state", l, got)
			}
		}
	}
}

// TestSimplifyConditions checks that a property with the same definition in several places does not need a case for each of them.
func TestSimplifyConditions(t *testing.T) {
	var parts []string
	for i := range 20 {
		parts = append(parts, fmt.Sprintf("(eventually(x == 3) implies always(x + %d < 5 + %d))", i, i))
	}
	p := temporalProgram(t, counters+"temporal property = ("+strings.Join(parts, " and ")+") implies always(x <= 3)\n}", "property")
	if r, err := Run(t.Context(), p, Options{Temporal: []int{2}}); err != nil || said(r.Temporal[2]) != "holds" {
		t.Errorf("%+v, %v", r, err)
	}
}

// TestStopAtManyNext stops at each question about one state with many next states. goint must not ask again or allocate more for the others after it.
func TestStopAtManyNext(t *testing.T) {
	const next = 50
	p := temporalProgram(t, fmt.Sprintf(`module main {
  var x: int
  action init = x' = 0
  action step = { nondet n = 1.to(%d).oneOf()  x' = n }
  temporal p = always(x >= 0)
}`, next), "p")
	_, _, err := runSearch(t.Context(), p, Options{Workers: 1}, func(s *search, _ *Result) error {
		g, err := s.graph(t.Context())
		if err != nil {
			return err
		}
		property, err := expand(s.workers[0].Worker, 2, p.Conditions[2].Formula)
		if err != nil {
			return err
		}
		defer func() { s.ask = nil }()
		for limit := 1; ; limit++ {
			asked := 0
			s.ask = func(int) {
				if asked++; asked == limit {
					s.stop.Store(true)
				}
			}
			o := s.observer(s.workers[0].Worker, g, property)
			_, err := o.observe(0)
			s.stop.Store(false)
			if err == nil {
				// It asks for each next state when it allocates, loads and evaluates.
				if limit <= 3*next {
					t.Errorf("only %d questions for %d next states", asked, next)
				}
				return nil
			}
			if err != exec.ErrStopped || asked != limit || len(o.rows) != min(limit-1, next) {
				t.Fatalf("stop at question %d: %v after %d questions, with memory for %d states", limit, err, asked, len(o.rows))
			}
		}
	})
	if err != nil {
		t.Fatal(err)
	}
}
