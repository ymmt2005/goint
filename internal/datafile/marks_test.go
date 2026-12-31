package datafile

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/value"
)

// till is a till with a limit. The tests change its lines.
const till = `module main {
  var sum: int
  var open: bool
  action init = all { sum' = 0, open' = true }
  action pay(n: int): bool =
    //goint:answer sum + n
    all {
      //goint:refuses closed
      open,
      //MUTANT
      //goint:refuses
      sum + n  <=  2,
      sum' = sum + n, open' = open,
    }
  action close = all { open, open' = false, sum' = sum }
  action step = any {
    { nondet n = Set(1, 2).oneOf() pay(n) },
    close,
  }
}
`

// TestMarksInFile has the whole file for a spec with reasons and answers. It takes init and step.
func TestMarksInFile(t *testing.T) {
	d, err := makeText(t, till, true)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		`{"version": 1, "histories": [` + "\n" + `[{"open": true, "sum": 0},`,
		` {"step": {"action": "pay", "with": {"n": 1}, "answer": 1}, "sum": 1}`,
		` {"step": {"action": "pay", "with": {"n": 2}, "refused": ["sum + n <= 2"]}}`,
		` {"step": {"action": "pay", "with": {"n": 1}, "refused": ["closed"]}}`,
		` {"step": {"action": "pay", "with": {"n": 2}, "refused": ["closed", "sum + n <= 2"]}}`,
		` {"step": {"action": "close", "with": {}}, "open": false}`,
	} {
		if !strings.Contains(string(d.JSON), want) {
			t.Errorf("no %s in\n%s", want, d.JSON)
		}
	}
	const note = "no history has a call that only one of these conditions forbids, since they have no //goint:refuses: main.qnt:15"
	if !slices.Equal(d.Notes, []string{note}) {
		t.Errorf("got the notes %q", d.Notes)
	}
}

// TestMutantsOfMarks checks which mutants a step of the histories notices, in those with all pairs and in random runs.
func TestMutantsOfMarks(t *testing.T) {
	for _, c := range []struct {
		name, old, new string
		noticed        bool
	}{
		{"no limit", "sum + n <= 2,", "", true},
		{"no limit, but something else", "sum + n <= 2,", "true,", true},
		{"too much", "sum + n <= 2,", "sum + n <= 3,", true},
		{"too little", "sum + n <= 2,", "sum + n <= 1,", true},
		{"another answer in the end", "sum' = sum + n, open' = open,", "sum' = sum + n + 0, open' = open,", false},
		{"another state", "sum' = sum + n, open' = open,", "sum' = sum + n, open' = false,", true},
		// The code must refuse the same calls, and the reasons are only for people.
		{"another reason", "sum + n <= 2,", "open and sum + n <= 2,", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			lines := "//goint:mutant m\n//@breaks x\n"
			at := "      //MUTANT\n"
			text := strings.Replace(till, at, "", 1)
			lines += "//@- " + c.old + "\n"
			if c.new != "" {
				lines += "//@+ " + c.new + "\n"
			}
			text = strings.ReplaceAll(text, "sum + n  <=  2", "sum + n <= 2")
			i := strings.Index(text, "      "+c.old)
			text = text[:i] + lines + text[i:]
			for _, states := range []int{0, 2} {
				read := func(string) ([]byte, error) { return []byte(text), nil }
				d, err := Make(t.Context(), Options{File: "main.qnt", Module: "main", Histories: true, Read: read, MaxStates: states, Sample: states > 0, MaxSteps: 300})
				if err != nil {
					t.Fatal(err)
				}
				if got := !strings.Contains(strings.Join(d.Notes, "; "), "these mutants: m"); got != c.noticed || states > 0 != strings.Contains(string(d.JSON), `"sample"`) {
					t.Errorf("with at most %d states, it is noticed: %v\n%q", states, got, d.Notes)
				}
			}
		})
	}
	// The next specs have a mutant on one line.
	notes := func(text string) string {
		t.Helper()
		var all []string
		for _, states := range []int{0, 1} {
			read := func(string) ([]byte, error) { return []byte(text), nil }
			d, err := Make(t.Context(), Options{File: "main.qnt", Module: "main", Histories: true, Read: read, MaxStates: states, Sample: states > 0, MaxSteps: 300})
			if err != nil {
				t.Fatal(err)
			}
			if states > 0 != strings.Contains(string(d.JSON), `"sample"`) {
				t.Errorf("with at most %d states: got %.80s", states, d.JSON)
			}
			all = append(all, fmt.Sprint(strings.Contains(strings.Join(d.Notes, "; "), "these mutants: m")))
		}
		return strings.Join(all, " ")
	}
	const spec = "module main {\n  var n: int\n  action init = n' = 0\n  action turn = n' = 1 - n\n%s\n  action step = %s\n}"
	const mutant = "//goint:mutant m\n//@breaks x\n//@- "

	// A call that changes nothing can be refused, too.
	if got := notes(fmt.Sprintf(spec, "  action look = all {\n//goint:refuses closed\n"+mutant+"n == 0,\n n == 0, n' = n }", "any { turn, look }")); got != "false false" {
		t.Errorf("nobody notices that a call without an effect is not refused: %s", got)
	}
	// With the mutant, a way ends with a mistake. No design has this call, so nothing is different, also not in the next way.
	const place = mutant + "[0, 0, 1][k] == 0\n//@+ [0, 0][k] == 0\n [0, 0, 1][k] == 0"
	for _, c := range []struct{ body, more string }{
		{"  action go(k) = all {\n//goint:refuses large\n k < 2,\n" + place + ",\n n' = 1 - n }", "turn"},
		{"  action inner(k) =\n//goint:answer k\n all { n' = 1 - n }\n  action go(k) = all { k > 0, inner(k),\n" + place + " }", "turn"},
	} {
		if got := notes(fmt.Sprintf(spec, c.body, "any { { nondet k = Set(1, 2).oneOf() go(k) }, "+c.more+" }")); got != "true true" {
			t.Errorf("a mistake in one way changes others: %s\n%s", got, c.body)
		}
	}

	// The mutant changes only the answer.
	text := strings.NewReplacer("    //goint:answer sum + n\n", "    //goint:answer double(n)\n", "  action pay", "  //goint:mutant m\n  //@breaks x\n  //@- 2 * n\n  //@+ n + 1\n  def double(n: int): int = 2 * n\n  action pay").Replace(till)
	if got := notes(text); got != "false false" {
		t.Errorf("nobody notices another answer: %s", got)
	}
	d, err := makeText(t, text, true)
	if err != nil {
		t.Fatal(err)
	}
	if len(d.Notes) != 1 || !strings.Contains(string(d.JSON), `"with": {"n": 2}, "answer": 4`) {
		t.Errorf("got the notes %q", d.Notes)
	}
}

// TestMarksInWays checks the comments in the parts of an action.
func TestMarksInWays(t *testing.T) {
	const text = `module main {
  var n: int
  var other: int
  action historyInit = all { n' = 0, other' = 0 }
  action inner(k) = all {
    //goint:refuses inner
    k < 2,
    n' = k,
  }
  // Nobody says what these parameters are.
  action given(b, v, does) =
    //goint:answer v
    all {
      //goint:refuses
      b,
      does, other' = 0,
    }
  action go(k: int): bool = %s
  action historyStep = { nondet k = Set(1, 2).oneOf() go(k) }
}`
	for _, c := range []struct{ body, want, mistake string }{
		{"all { inner(k), other' = 0 }", `"with": {"k": 2}, "refused": ["inner"]}}`, ""},
		// Something else allows the call. The first condition gives the step the name go.
		{"any { all { k > 0, inner(k), other' = 0 }, all { k == 2, n' = 5, other' = 0 } }", `"with": {"k": 2}}, "n": 5}`, ""},
		{"if (k > 0) any { all {\n//goint:refuses inner\n k < 2, n' = 0, other' = 0 }, all {\n//goint:refuses outer\n k < 2, n' = 0, other' = 0 } } else all { n' = n, other' = 0 }", `"refused": ["inner", "outer"]`, ""},
		{"all { if (k == 1) all { n' = 1 } else inner(k), other' = 0 }", `"refused": ["inner"]`, ""},
		// The first condition says why, so the second one need not have a value.
		{"all {\n//goint:refuses large\n k < 2,\n//goint:refuses place\n [0, 0][k] == 0, n' = k, other' = 0 }", `"refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2,\n [0, 0][k] == 0, n' = k, other' = 0 }", "", "The code must refuse this call (large)."},
		{"all {\n//goint:refuses place\n [0, 0][k] == 0, n' = k, other' = 0 }", "", "main.qnt:20:"},
		// The answer is a value in the state before, also below a refusal, where there is none.
		{"\n//goint:answer [7, 8][k]\n all {\n//goint:refuses large\n k < 2, n' = k, other' = 0 }", `"with": {"k": 1}, "answer": 8}`, ""},
		{"\n//goint:answer [7, 8][k]\n all { n' = k, other' = 0 }", "", "main.qnt:19:"},
		{"any {\n//goint:answer \"a\"\n all { k == 1, n' = k, other' = 0 },\n//goint:answer \"b\"\n all { k == 2, n' = k, other' = 0 } }", `"with": {"k": 2}, "answer": "b"}`, ""},
		// Nothing happens in a step that the code refuses, so an assignment need not have a value.
		{"all {\n//goint:refuses large\n k < 2, n' = [0, 0][k], other' = 0 }", `"refused": ["large"]`, ""},
		{"any {\n given(k == 1, k, n' = k), all { k == 9, n' = 9, other' = 9 } }", `"with": {"b": true, "v": 1}, "answer": 1}, "n": 1}`, ""},
		{"any {\n given(k == 1, k, n' = k), all { k == 9, n' = 9, other' = 9 } }", `"with": {"b": false, "v": 2}, "refused": ["b"]}`, ""},
		{"any {\n given(all { n' = 1, true }, k, n' = k), all { k == 9, n' = 9, other' = 9 } }", "", "main.qnt:19:2: [goint] //goint:refuses must stand above a condition"},
		{"any {\n given(k == 1, k + (n' = 1), n' = k), all { k == 9, n' = 9, other' = 9 } }", "", "main.qnt:"},
		{"\n//goint:answer given\n all { n' = k, other' = 0 }", "", "an operator is no value"},
		{"\n//goint:answer (x => x)\n all { n' = k, other' = 0 }", "", "main.qnt:19:"},
		{"\n//goint:answer x => x\n all { n' = k, other' = 0 }", "", "main.qnt:19:"},
		{"\n//goint:answer Nat\n all { n' = k, other' = 0 }", "", "main.qnt:19:16: "},
		{"\n//goint:answer enabled(n' = 1)\n all { n' = k, other' = 0 }", "", "main.qnt:19:"},
		{"\n//goint:answer next(n)\n all { n' = k, other' = 0 }", "", "main.qnt:19:"},
		{"\n//goint:answer 1.to(2)\n all { n' = k, other' = 0 }", `"answer": [1, 2]`, ""},
		{"\n//goint:answer 1\n all {\n//goint:answer 2\n all { n' = k }, other' = 0 }", "", "main.qnt:19:16: [goint] the step has another answer already"},
	} {
		d, err := makeText(t, fmt.Sprintf(text, c.body), true)
		if err != nil {
			if c.mistake == "" || !strings.Contains(err.Error(), c.mistake) {
				t.Errorf("%s: got %v, want %q", c.body, err, c.mistake)
			}
			continue
		}
		if c.mistake != "" || !strings.Contains(string(d.JSON), c.want) {
			t.Errorf("%s: want %q%s in\n%s", c.body, c.want, c.mistake, d.JSON)
		}
	}
}

// TestUnclearAnswer has a call with two answers.
func TestUnclearAnswer(t *testing.T) {
	const text = "module main {\n  var n: int\n  action init = n' = 0\n  action go = any {\n//goint:answer 1\n all { n' = 1 - n },\n//goint:answer %d\n all { n' = 1 - n } }\n  action step = go\n}"
	for second, want := range map[int]bool{1: false, 2: true} {
		for _, states := range []int{0, 1} {
			read := func(string) ([]byte, error) { return fmt.Appendf(nil, text, second), nil }
			d, err := Make(t.Context(), Options{File: "main.qnt", Module: "main", Histories: true, Read: read, MaxStates: states, Sample: states > 0, MaxSteps: 50})
			if err != nil {
				t.Fatal(err)
			}
			if got := strings.Contains(strings.Join(d.Notes, "; "), "go can lead from one state to different ones, or has different answers there"); got != want {
				t.Errorf("the second answer %d: got the notes %q", second, d.Notes)
			}
		}
	}
}

// TestActionsOfHistories checks which actions the histories take.
func TestActionsOfHistories(t *testing.T) {
	const text = "module main {\n  var n: int\n  action init = n' = 1\n  action step = n' = 1\n%s}"
	for _, c := range []struct{ more, want string }{
		{"", `{"n": 1}`},
		{"  action historyInit = n' = 2\n  action historyStep = n' = 2\n", `{"n": 2}`},
		{"  action historyInit = n' = 2\n", "historyStep"},
		{"  action historyStep = n' = 2\n", "historyInit"},
	} {
		d, err := makeText(t, fmt.Sprintf(text, c.more), true)
		if err != nil {
			if !strings.Contains(err.Error(), c.want) {
				t.Errorf("%s: got %v, want %s", c.more, err, c.want)
			}
		} else if !strings.Contains(string(d.JSON), c.want) {
			t.Errorf("%s: no %s in\n%s", c.more, c.want, d.JSON)
		}
	}
	const kind = "module main {\n  var kind: int\n  action init = kind' = 1\n  action step = all {\n//goint:refuses\n kind == 1, kind' = 2 }\n}"
	if _, err := makeText(t, kind, true); err == nil || !strings.Contains(err.Error(), "goint would not look at //goint:refuses") {
		t.Errorf("a variable kind: got %v", err)
	}
}

// world is a way through a part of an action, for a slow evaluator that follows the rules of the manual.
type world struct {
	a, b, i      int
	nextA, nextB int
	reasons      []string
	answer       string
}

var errWorld = errors.New("a mistake in the spec")

// act is a part of an action: its text, and the ways through it. An error ends the whole step.
type act struct {
	text string
	run  func(w world) ([]world, error)
}

// testCond is a condition. It returns an error where the text has one.
type testCond struct {
	text string
	is   func(w world) (bool, error)
}

func randomCond(r *rand.Rand) testCond {
	n := r.IntN(3)
	switch r.IntN(5) {
	case 0:
		return testCond{fmt.Sprintf("a == %d", n), func(w world) (bool, error) { return w.a == n, nil }}
	case 1:
		return testCond{fmt.Sprintf("b != %d", n), func(w world) (bool, error) { return w.b != n, nil }}
	case 2:
		return testCond{"a <= i or b == 2", func(w world) (bool, error) { return w.a <= w.i || w.b == 2, nil }}
	case 3:
		// This fails if there is no such place.
		return testCond{"[1, 0][b] == i", func(w world) (bool, error) {
			if w.b > 1 {
				return false, errWorld
			}
			return 1-w.b == w.i, nil
		}}
	}
	return testCond{"i == 0", func(w world) (bool, error) { return w.i == 0, nil }}
}

// guard is a condition of an action, sometimes with a reason to refuse.
func guard(r *rand.Rand) act {
	c := randomCond(r)
	reason, comment := "", ""
	switch r.IntN(3) {
	case 0:
		reason, comment = c.text, "//goint:refuses\n"
	case 1:
		reason = fmt.Sprintf("reason %d", r.IntN(3))
		comment = "//goint:refuses  " + strings.ReplaceAll(reason, " ", "  ") + " \n"
	}
	return act{"\n" + comment + c.text, func(w world) ([]world, error) {
		ok, err := c.is(w)
		switch {
		case err != nil && reason != "" && len(w.reasons) > 0:
			return []world{w}, nil
		case err != nil:
			return nil, err
		case ok:
			return []world{w}, nil
		case reason == "":
			return nil, nil
		}
		w.reasons = append(slices.Clone(w.reasons), reason)
		return []world{w}, nil
	}}
}

func all(parts ...act) act {
	var texts []string
	for _, p := range parts {
		texts = append(texts, p.text)
	}
	return act{"all { " + strings.Join(texts, ", ") + " }", func(w world) ([]world, error) {
		worlds := []world{w}
		for _, p := range parts {
			var after []world
			for _, w := range worlds {
				more, err := p.run(w)
				if err != nil {
					return nil, err
				}
				after = append(after, more...)
			}
			worlds = after
		}
		return worlds, nil
	}}
}

// body is an action that sets both variables, in one or more ways.
func body(r *rand.Rand, depth int) act {
	var out act
	switch k := r.IntN(6); {
	case depth == 0 || k == 0:
		x, y := r.IntN(3), r.IntN(3)
		out = act{fmt.Sprintf("all { a' = %d, b' = (b + %d) %% 3 }", x, y), func(w world) ([]world, error) {
			w.nextA, w.nextB = x, (w.b+y)%3
			return []world{w}, nil
		}}
	case k == 1:
		c, x, y := randomCond(r), body(r, depth-1), body(r, depth-1)
		out = act{"if (" + c.text + ") " + x.text + " else " + y.text, func(w world) ([]world, error) {
			ok, err := c.is(w)
			if err != nil {
				return nil, err
			}
			if ok {
				return x.run(w)
			}
			return y.run(w)
		}}
	case k == 2:
		x, y := body(r, depth-1), body(r, depth-1)
		out = act{"any { " + x.text + ", " + y.text + " }", func(w world) ([]world, error) {
			xs, err := x.run(w)
			if err != nil {
				return nil, err
			}
			ys, err := y.run(w)
			return append(xs, ys...), err
		}}
	default:
		parts := []act{guard(r), body(r, depth-1)}
		if r.IntN(2) == 0 {
			parts = append(parts, guard(r))
		}
		out = all(parts...)
	}
	if r.IntN(5) > 0 {
		return out
	}
	n := r.IntN(2)
	return act{fmt.Sprintf("{\n//goint:answer a + i * %d\n%s }", n, out.text), func(w world) ([]world, error) {
		worlds, err := out.run(w)
		for i, w := range worlds {
			if len(w.reasons) > 0 {
				continue
			}
			if w.answer != "" {
				return nil, errWorld
			}
			worlds[i].answer = fmt.Sprint(w.a + w.i*n)
		}
		return worlds, err
	}}
}

// callsIn returns the steps from a state of a slow evaluator, as texts.
func callsIn(steps map[string][]act, a, b int) ([]string, error) {
	var out []string
	for name, acts := range steps {
		for i := range 2 {
			var allowed bool
			var refused []string
			for _, x := range acts {
				worlds, err := x.run(world{a: a, b: b, i: i})
				if err != nil {
					return nil, err
				}
				for _, w := range worlds {
					if refused = append(refused, w.reasons...); len(w.reasons) == 0 {
						allowed = true
						out = append(out, fmt.Sprintf("%s(%d) to %d, %d, answer %s", name, i, w.nextA, w.nextB, w.answer))
					}
				}
			}
			if slices.Sort(refused); !allowed && len(refused) > 0 {
				out = append(out, fmt.Sprintf("%s(%d) refused %q", name, i, slices.Compact(refused)))
			}
		}
	}
	slices.Sort(out)
	return slices.Compact(out), nil
}

// TestRefusalsByRule compares the steps of random specs with those of a slow evaluator that has nothing in common with goint.
func TestRefusalsByRule(t *testing.T) {
	var refusals, answers, mistakes int
	for seed := range uint64(1500) {
		r := rand.New(rand.NewPCG(seed, 50))
		p, q := all(guard(r), guard(r), body(r, 2)), body(r, 3)
		// The second way to the same action can have a condition around it.
		around := all(guard(r), p)
		text := "module main {\n var a: int\n var b: int\n action historyInit = all { a' = 0, b' = 0 }\n action p(i: int): bool = " + p.text + "\n action q(i: int): bool = " + q.text +
			"\n action historyStep = {\n nondet i = Set(0, 1).oneOf()\n any { p(i), q(i), " + strings.Replace(around.text, p.text, "p(i)", 1) + " }\n }\n}"
		read := func(string) ([]byte, error) { return []byte(text), nil }
		plain, err := resolve.LoadWith("main.qnt", read)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, text)
		}
		if _, err := mutant.ReadAll(plain); err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, text)
		}
		marked, err := resolve.LoadWith("main.qnt", mutant.WithMarks(read))
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, text)
		}
		m, err := marked.Main("main")
		if err != nil {
			t.Fatal(err)
		}
		program, err := compile.Module(marked, m, []string{initName, stepName}, nil)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, text)
		}
		_, g, err := check.Visit(t.Context(), program, check.Options{Calls: stepName})
		steps := map[string][]act{"p": {p, around}, "q": {q}}
		if err != nil {
			// The slow evaluator must find a mistake, too, in some state that it reaches.
			if !reachesMistake(steps) {
				t.Fatalf("seed %d: %v\n%s", seed, err, text)
			}
			mistakes++
			continue
		}
		if len(g.Calls) == 0 {
			continue
		}
		for state := range uint32(g.Len()) {
			number := func(name string) int {
				v, _ := g.Value(state, slices.IndexFunc(g.Vars, func(n string) bool { return n == name }))
				return value.Index(v)
			}
			a, b := number("a"), number("b")
			want, err := callsIn(steps, a, b)
			if err != nil {
				t.Fatalf("seed %d, a = %d, b = %d: goint has no mistake\n%s", seed, a, b, text)
			}
			var got []string
			next, calls := g.Steps(state)
			for k, c := range calls {
				c := g.Calls[c]
				i := c.Data[0].Value
				if len(c.Refused) > 0 {
					refusals++
					if next[k] != state || c.Answer != nil {
						t.Fatalf("seed %d: %v is refused, and does something\n%s", seed, c, text)
					}
					got = append(got, fmt.Sprintf("%s(%v) refused %q", c.Action, i, c.Refused))
					continue
				}
				answer := ""
				if c.Answer != nil {
					answers++
					answer = c.Answer.String()
				}
				to := map[string]value.Value{}
				for v, name := range g.Vars {
					to[name], _ = g.Value(next[k], v)
				}
				got = append(got, fmt.Sprintf("%s(%v) to %v, %v, answer %s", c.Action, i, to["a"], to["b"], answer))
			}
			if slices.Sort(got); !slices.Equal(got, want) {
				t.Fatalf("seed %d, a = %d, b = %d: got\n%s\nwant\n%s\n%s", seed, a, b, strings.Join(got, "\n"), strings.Join(want, "\n"), text)
			}
		}
	}
	if refusals < 1000 || answers < 1000 || mistakes < 100 {
		t.Errorf("only %d refusals, %d answers and %d specs with a mistake", refusals, answers, mistakes)
	}
}

// reachesMistake reports whether the slow evaluator finds a mistake in a state that it reaches.
func reachesMistake(steps map[string][]act) bool {
	seen := map[[2]int]bool{{0, 0}: true}
	for queue := [][2]int{{0, 0}}; len(queue) > 0; queue = queue[1:] {
		at := queue[0]
		all, err := callsIn(steps, at[0], at[1])
		if err != nil {
			return true
		}
		for _, c := range all {
			var name string
			var to [2]int
			if n, _ := fmt.Sscanf(strings.ReplaceAll(c, "(", " ("), "%s", &name); n == 1 && strings.Contains(c, " to ") {
				_, rest, _ := strings.Cut(c, " to ")
				if _, err := fmt.Sscanf(rest, "%d, %d,", &to[0], &to[1]); err != nil {
					panic(err)
				}
				if !seen[to] {
					seen[to] = true
					queue = append(queue, to)
				}
			}
		}
	}
	return false
}
