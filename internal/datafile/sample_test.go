package datafile

import (
	"cmp"
	"errors"
	"fmt"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/specgen"
)

// simpleSample is the choice as manual/src/data-files.md has it, in the simplest form. It returns the runs that it keeps, and from how many. notices says which mutants each step notices.
func simpleSample(walks *check.Walks, names []string, room int, notices func(w *check.Walk, step int) []string) (out []check.Walk, from int) {
	has, steps := map[string]bool{}, 0
	// news returns the mutants and the pairs of a run that are not there yet.
	news := func(w *check.Walk) (mutants, pairs map[string]bool) {
		mutants, pairs = map[string]bool{}, map[string]bool{}
		for i, c := range w.Calls {
			call := walks.Call(c)
			facts := map[string]bool{"always": true}
			add := func(at string, f string) { facts[at+f] = true }
			for _, a := range call.Data {
				eachFact(a.Name, a.Value, func(f string) { add("with ", f) })
			}
			for v, name := range names {
				if walks.Reads[v] {
					eachFact(name, walks.Value(v, w.States[i][v]), func(f string) { add("before ", f) })
				} else {
					eachFact(name, walks.Value(v, w.States[i+1][v]), func(f string) { add("after ", f) })
				}
			}
			for f := range facts {
				for g := range facts {
					if q := fmt.Sprintf("%q %q %q", call.Action, min(f, g), max(f, g)); !has[q] {
						pairs[q] = true
					}
				}
			}
			for _, m := range notices(w, i) {
				if !has[m] {
					mutants[m] = true
				}
			}
		}
		return mutants, pairs
	}
	had := map[string]bool{}
	text := func(w *check.Walk) string { return fmt.Sprint(w.States, w.Calls) }
	for useless := 0; steps < room && useless < 100; {
		group := walks.Make(from, 10, 100)
		from += 10
		best, most, rate := -1, -1, 0.0
		for i := range group {
			if had[text(&group[i])] {
				continue
			}
			mutants, pairs := news(&group[i])
			r := float64(len(pairs)) / float64(len(group[i].Calls))
			if len(mutants) > most || len(mutants) == most && (r > rate || r == rate && len(group[i].Calls) > len(group[best].Calls)) {
				best, most, rate = i, len(mutants), r
			}
		}
		if best < 0 {
			useless++
			continue
		}
		useless, had[text(&group[best])] = 0, true
		w := group[best]
		n := min(len(w.Calls), room-steps)
		w.States, w.Calls = w.States[:n+1], w.Calls[:n]
		mutants, pairs := news(&w)
		for q := range mutants {
			has[q] = true
		}
		for q := range pairs {
			has[q] = true
		}
		out, steps = append(out, w), steps+n
	}
	slices.SortStableFunc(out, func(a, b check.Walk) int { return cmp.Compare(len(a.Calls), len(b.Calls)) })
	return out, from
}

// sampleOf compares the choice with the simplest form, for several numbers of steps and workers.
func sampleOf(t *testing.T, program *core.Program, mutants []*mutated, notices func(walks *check.Walks, w *check.Walk, step int) []string) (runs int) {
	t.Helper()
	names := make([]string, len(program.Vars))
	for i, v := range program.Vars {
		names[i] = v.Name
	}
	for _, room := range []int{7, 701} {
		walks, err := check.NewWalks(program, nil, stepName, new(atomic.Bool))
		if err != nil {
			t.Fatal(err)
		}
		if len(walks.Make(0, 1, 1)[0].Calls) == 0 {
			return 0
		}
		want, from := simpleSample(walks, names, room, func(w *check.Walk, step int) []string { return notices(walks, w, step) })
		for _, workers := range []int{1, 5} {
			before := runtime.GOMAXPROCS(workers)
			s, end, err := newSampler(never, program, nil, names, stepName, mutants)
			if err != nil {
				t.Fatal(err)
			}
			got, err := s.choose(room)
			end()
			runtime.GOMAXPROCS(before)
			if err != nil {
				t.Fatal(err)
			}
			steps := 0
			for _, w := range want {
				steps += len(w.Calls)
			}
			if got.steps != steps || got.from != from || len(got.runs) != len(want) {
				t.Fatalf("got %d runs of %d with %d steps, want %d of %d with %d", len(got.runs), got.from, got.steps, len(want), from, steps)
			}
			for i, r := range got.runs {
				same := len(r.states) == len(want[i].States) && len(r.calls) == len(want[i].Calls)
				for j := 0; same && j < len(r.states); j++ {
					for v := range names {
						x, _ := got.Value(r.states[j], v)
						same = same && x.String() == walks.Value(v, want[i].States[j][v]).String()
					}
					same = same && (j == 0 || got.calls[r.calls[j-1]].Compare(walks.Call(want[i].Calls[j-1])) == 0)
				}
				if !same {
					t.Fatalf("%d steps, %d workers: run %d is wrong", room, workers, i)
				}
			}
			runs += len(got.runs)
		}
	}
	return runs
}

// TestSampleByRule compares the choice with the simplest form of the rule for random specs.
func TestSampleByRule(t *testing.T) {
	runs, specs := 0, 0
	for seed := range uint64(30) {
		p, m, err := specgen.Load(specgen.NewModel(seed, specgen.Options{Depth: 2, Passed: true, Nested: true, Tests: 1}).Files)
		if err != nil {
			t.Fatal(err)
		}
		program, err := compile.Module(p, m, []string{"init", "step"}, nil)
		if err != nil {
			t.Fatal(err)
		}
		if _, g, err := check.Visit(t.Context(), program, check.Options{}); err != nil || g.Initial != 1 {
			continue
		}
		if n := sampleOf(t, program, nil, func(*check.Walks, *check.Walk, int) []string { return nil }); n > 0 {
			runs, specs = runs+n, specs+1
		}
	}
	t.Logf("%d runs of %d specs", runs, specs)
	if runs < 400 || specs < 20 {
		t.Error("too few of them")
	}
}

// TestSampleAnswer has a variable that no step reads, so its facts are those after a step.
func TestSampleAnswer(t *testing.T) {
	p, m, err := specgen.Load(map[string]string{"main.qnt": `module main {
  var n: int
  var answer: (int, str)
  action go(k) = all { n' = (n + k) % 7, answer' = (n * k, if (n > k) "large" else "small") }
  action init = all { n' = 0, answer' = (0, "none") }
  action step = { nondet k = 1.to(5).oneOf() go(k) }
}`})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, m, []string{"init", "step"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if n := sampleOf(t, program, nil, func(*check.Walks, *check.Walk, int) []string { return nil }); n < 10 {
		t.Errorf("got %d runs", n)
	}
}

// TestSampleMutants checks that a run counts more if it is the first to notice a mutant, with the simplest form of the rule and mutants whose steps are easy to name.
func TestSampleMutants(t *testing.T) {
	text := shop
	for i, m := range [][3]string{{"//TAKE", "sold < 2", "sold < 1"}, {"//LOOK", "Set(7, 8)", "Set(8)"}, {"//LINE", "n + 1", "if (n == 1) 1 / 0 else 1"}, {"//LAST", "seen == 8", "seen > 6"}, {"//LAST", "sold' = 9", "sold' = 8"}} {
		text = strings.Replace(text, m[0]+"\n", fmt.Sprintf("//goint:mutant m%d\n  //@breaks small\n  //@- %s\n  //@+ %s\n\n  %s\n", i, m[1], m[2], m[0]), 1)
	}
	o := Options{File: "main.qnt", init: initName, step: stepName, Read: func(string) ([]byte, error) { return []byte(text), nil }}
	p, m, err := specgen.Load(map[string]string{"main.qnt": text})
	if err != nil {
		t.Fatal(err)
	}
	all, err := mutant.ReadAll(p)
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, m, []string{initName, stepName}, nil)
	if err != nil {
		t.Fatal(err)
	}
	mutants, others, err := compileMutants(o, "main", program.Vars, all)
	if err != nil || len(mutants) != 5 || len(others) != 0 {
		t.Fatalf("got %d mutants, %v, %v", len(mutants), others, err)
	}
	sold := slices.IndexFunc(program.Vars, func(v *core.Var) bool { return v.Name == "sold" })
	runs := sampleOf(t, program, mutants, func(walks *check.Walks, w *check.Walk, step int) (out []string) {
		call, before := walks.Call(w.Calls[step]), walks.Value(sold, w.States[step][sold]).String()
		switch call.Action {
		case "take":
			if before == "1" {
				out = append(out, "m0", "m2")
			}
		case "look":
			if call.Data[0].Value.String() == "7" {
				out = append(out, "m1")
			}
		case stepName:
			out = append(out, "m4")
		}
		return out
	})
	if runs < 15 {
		t.Errorf("got %d runs", runs)
	}
}

// TestSampleRareMutants has mutants that only some of the runs of a group notice, each at one choice of many. So it matters that they count before the pairs.
func TestSampleRareMutants(t *testing.T) {
	const rare = 8
	var comments strings.Builder
	for i := range rare {
		fmt.Fprintf(&comments, "  //goint:mutant m%d\n  //@breaks none\n  //@- k > 0\n  //@+ k > 0 and k != %d\n\n", i+1, i+1)
	}
	text := "module main {\n  var n: int\n" + comments.String() + `  action go(k) = all { k > 0, n' = (n + k) % 7 }
  action historyInit = n' = 0
  action historyStep = { nondet k = 1.to(150).oneOf() go(k) }
}`
	p, m, err := specgen.Load(map[string]string{"main.qnt": text})
	if err != nil {
		t.Fatal(err)
	}
	all, err := mutant.ReadAll(p)
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, m, []string{initName, stepName}, nil)
	if err != nil {
		t.Fatal(err)
	}
	o := Options{File: "main.qnt", init: initName, step: stepName, Read: func(string) ([]byte, error) { return []byte(text), nil }}
	mutants, _, err := compileMutants(o, "main", program.Vars, all)
	if err != nil || len(mutants) != rare {
		t.Fatalf("got %d mutants, %v", len(mutants), err)
	}
	sampleOf(t, program, mutants, func(walks *check.Walks, w *check.Walk, step int) []string {
		k, err := strconv.Atoi(walks.Call(w.Calls[step]).Data[0].Value.String())
		if err != nil {
			t.Fatal(err)
		}
		if k <= rare {
			return []string{fmt.Sprintf("m%d", k)}
		}
		return nil
	})
}

// TestSampleInstead checks when histories are random runs, and what goint says about them.
func TestSampleInstead(t *testing.T) {
	const text = `module main {
  var n: int
  //goint:mutant far
  //@breaks none
  //@- n < 50
  //@+ n < 49
  action go(k) = all { n < 50, n' = n + k }
  action historyInit = n' = 0
  action historyStep = { nondet k = Set(1, 2).oneOf() go(k) }
}`
	make := func(text string, o Options) (*Data, error) {
		o.File, o.Histories, o.Read = "main.qnt", true, func(string) ([]byte, error) { return []byte(text), nil }
		return Make(t.Context(), o)
	}
	for _, c := range []struct {
		o      Options
		sample bool
		limit  check.Limit
	}{
		{Options{MaxStates: 52, Sample: true}, false, 0},
		{Options{MaxStates: 51, Sample: true}, true, 0},
		{Options{MaxStates: 1, Sample: true}, true, 0},
		{Options{MaxStates: 51}, false, check.StatesLimit},
		{Options{MaxStates: 51, Sample: true, SharedHeap: true}, true, 0},
		{Options{MaxHeap: 1, Sample: true, SharedHeap: true}, false, check.HeapLimit},
	} {
		d, err := make(text, c.o)
		if c.limit != 0 {
			if l := (*LimitError)(nil); !errors.As(err, &l) || l.Limit != c.limit {
				t.Errorf("%+v: got %v", c.o, err)
			}
			continue
		}
		if err != nil {
			t.Errorf("%+v: %v", c.o, err)
			continue
		}
		if got := strings.HasPrefix(string(d.JSON), `{"version": 1, "sample": {"from": `); got != c.sample || got != (d.Warning != "") {
			t.Errorf("%+v: got %.60s with the warning %q", c.o, d.JSON, d.Warning)
		}
		if _, from, _ := strings.Cut(strings.Split(d.Warning, ".\n")[0], "chosen from "); c.sample && !strings.HasPrefix(string(d.JSON), `{"version": 1, "sample": {"from": `+from+`}, "histories": [`) {
			t.Errorf("%+v: got %.60s with the warning %q", c.o, d.JSON, d.Warning)
		}
		if c.sample && !strings.Contains(d.Summary, " histories with 40000 steps, from random runs") {
			t.Errorf("%+v: got %q", c.o, d.Summary)
		}
	}
	for want, change := range map[string][2]string{
		"none of these histories notices these mutants: far":  {"n < 49", "n < 51"},
		"go(k = 1) can lead from one state to different ones": {"n' = n + k }", "any { n' = n + k, n' = n + k + 7 } }"},
	} {
		text := strings.Replace(text, change[0], change[1], 1)
		d, err := make(text, Options{MaxStates: 5, MaxSteps: 300, Sample: true})
		if err != nil {
			t.Fatal(err)
		}
		if !slices.ContainsFunc(d.Notes, func(n string) bool { return strings.HasPrefix(n, want) }) {
			t.Errorf("got the notes %q, want %q", d.Notes, want)
		}
		if !strings.Contains(d.Summary, " with 300 steps") {
			t.Errorf("got %q", d.Summary)
		}
	}
	// All steps have the same chance, so an action with one choice beside many others can be missing.
	if d, err := make(`module main {
  var n: int
  action write(k) = n' = k
  action crash = n' = 0
  action historyInit = n' = 0
  action historyStep = any { crash, { nondet k = 1.to(1000).oneOf() write(k) } }
}`, Options{MaxStates: 5, MaxSteps: 5, Sample: true}); err != nil || !slices.Equal(d.Notes, []string{"these actions were possible, but no history has them: crash"}) {
		t.Errorf("got %+v, %v", d, err)
	}
	// All random runs are the same here, and one of them is enough.
	d, err := make(strings.Replace(text, "Set(1, 2)", "Set(1)", 1), Options{MaxStates: 5, Sample: true})
	if err != nil || d.Summary != "1 history with 50 steps, from random runs" || !strings.Contains(d.Warning, "These histories are 1 random run, chosen from 1010.") {
		t.Errorf("got %+v, %v", d, err)
	}
	// goint stops before it knows how many initial states there are.
	_, err = make(strings.Replace(text, "historyInit = n' = 0", "historyInit = { nondet k = 1.to(1000).oneOf() n' = k }", 1), Options{MaxStates: 5, Sample: true})
	if l := (*LimitError)(nil); !errors.As(err, &l) || l.CanSample {
		t.Errorf("got %v", err)
	}
	// The run would notice the mutant, but only after the steps for which there is room.
	for room, noticed := range map[int]bool{3: false, 100: true} {
		d, err := make(text, Options{MaxStates: 5, MaxSteps: room, Sample: true})
		if err != nil {
			t.Fatal(err)
		}
		if got := !slices.Contains(d.Notes, "none of these histories notices these mutants: far"); got != noticed {
			t.Errorf("%d steps: got the notes %q", room, d.Notes)
		}
	}
	for want, change := range map[string][2]string{
		"[violation] small: false after ": {"  action historyInit", "  invariant small = n < 30\n  action historyInit"},
		"[QNT503]":                        {"n' = n + k", "n' = n + k + 0 / (n - 30)"},
		"historyStep allows no step":      {"n < ", "n > 7"},
		"two values with the name k":      {"go(k) }\n}", "{ nondet j = Set(1).oneOf() twice(j) } }\n  action twice(k) = { nondet k = Set(3).oneOf() n' = n + k }\n}"},
	} {
		d, err := make(strings.ReplaceAll(text, change[0], change[1]), Options{MaxStates: 5, MaxSteps: 300, Sample: true})
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("got %v, %v, want %q", d, err, want)
		}
	}
}

// TestSampleAfterSearch has a model with room for all of its states, but not for the choice of the histories.
func TestSampleAfterSearch(t *testing.T) {
	const most = 32 << 20
	text := `module main {
  var a: int
  var b: int
  action right = all { a < 600, a' = a + 1, b' = b }
  action up = all { b < 600, a' = a, b' = b + 1 }
  action historyInit = all { a' = 0, b' = 0 }
  action historyStep = any { right, up }
}`
	p, m, err := specgen.Load(map[string]string{"main.qnt": text})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, m, []string{initName, stepName}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if _, g, err := check.Visit(t.Context(), program, check.Options{MaxHeap: most, Calls: stepName}); err != nil || g == nil {
		t.Fatalf("the search does not fit, so this tests nothing: %v", err)
	}
	for _, o := range []Options{{Sample: true}, {}, {Sample: true, SharedHeap: true}} {
		o.File, o.Histories, o.MaxSteps, o.MaxHeap, o.Read = "main.qnt", true, 200, most, func(string) ([]byte, error) { return []byte(text), nil }
		d, err := Make(t.Context(), o)
		if o.Sample && !o.SharedHeap {
			if err != nil || !strings.HasSuffix(d.Summary, " with 200 steps, from random runs") || d.Limit != check.HeapLimit {
				t.Errorf("got %+v, %v", d, err)
			}
			continue
		}
		if l := (*LimitError)(nil); !errors.As(err, &l) || l.Limit != check.HeapLimit || l.CanSample == o.Sample {
			t.Errorf("shared %v: got %v", o.SharedHeap, err)
		}
	}
}

// TestSampleText checks that the text of a violation does not depend on which run comes first to an equal set.
func TestSampleText(t *testing.T) {
	text := `module main {
  var n: int
  var m: int
  action go(a) = all { n' = n + 1, m' = a.size() }
  action pick(k) = all { m' = k, n' = n + 1 }
  action historyInit = all { n' = 0, m' = 0 }
  action historyStep = if (n == 0) { nondet k = 1.to(50).oneOf() pick(k) } else if (m % 2 == 0) go(1.to(if (n > 0) 3 else 4)) else go(Set(1, 2, 3))
  invariant small = n < 5
}`
	for range 20 {
		_, err := Make(t.Context(), Options{File: "main.qnt", Histories: true, Sample: true, MaxStates: 5, MaxSteps: 200, Read: func(string) ([]byte, error) { return []byte(text), nil }})
		if err == nil || !strings.Contains(err.Error(), "go(a = Set(1, 2, 3))") || strings.Contains(err.Error(), "1.to") {
			t.Fatalf("got %v", err)
		}
	}
}
