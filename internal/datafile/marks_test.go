package datafile

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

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
		{"nothing else", "sum' = sum + n, open' = open,", "sum' = sum + n + 0, open' = open,", false},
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
			for _, sampled := range []bool{false, true} {
				d, err := makeMarked(t, text, sampled)
				if err != nil {
					t.Fatal(err)
				}
				if got := !strings.Contains(strings.Join(d.Notes, "; "), "these mutants: m"); got != c.noticed {
					t.Errorf("random runs: %v: it is noticed: %v\n%q", sampled, got, d.Notes)
				}
			}
		})
	}
	// A mutant can leave a comment above something else, here or where the action is called, or take the end of the block along.
	for _, body := range []string{
		"  action go(k) =\n//goint:mutant m\n//@breaks x\n//@- n' = k\n//@+ k > 5\n n' = k\n  action around(k) = all {\n//goint:refuses large\n k < 2,\n//goint:answer k\n go(k) }",
		"  action around(k) = all { n' = k,\n//goint:mutant m\n//@breaks x\n//@- k < 2 }\n//@+ }\n//goint:refuses large\n k < 2 }",
	} {
		d, err := makeMarked(t, "module main {\n  var n: int\n  action init = n' = 0\n"+body+"\n  action step = { nondet k = Set(1, 2).oneOf() around(k) }\n}", false)
		if err != nil {
			t.Errorf("%v\n%s", err, body)
		} else if strings.Contains(strings.Join(d.Notes, "; "), "these mutants") {
			t.Errorf("nobody notices the mutant: %q\n%s", d.Notes, body)
		}
	}
	// The next specs have a mutant on one line.
	notes := func(text string) string {
		t.Helper()
		var all []string
		for _, sampled := range []bool{false, true} {
			d, err := makeMarked(t, text, sampled)
			if err != nil {
				t.Fatal(err)
			}
			all = append(all, fmt.Sprint(strings.Contains(strings.Join(d.Notes, "; "), "these mutants: m")))
		}
		return strings.Join(all, " ")
	}
	const spec = "module main {\n  var n: int\n  action init = n' = 0\n  action turn = n' = 1 - n\n%s\n  action step = %s\n}"
	const change = "//goint:mutant m\n//@breaks x\n//@- "

	// A call that changes nothing can be refused, too.
	if got := notes(fmt.Sprintf(spec, "  action look = all {\n//goint:refuses closed\n"+change+"n == 0,\n n == 0, n' = n }", "any { turn, look }")); got != "false false" {
		t.Errorf("nobody notices that a call without an effect is not refused: %s", got)
	}
	// With the mutant, a way ends with a mistake. No design has this call, so nothing is different, also not in the next way.
	const place = change + "[0, 0, 1][k] == 0\n//@+ [0, 0][k] == 0\n [0, 0, 1][k] == 0"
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
  type T = A(int) | B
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
  action place(j, k) = n' = j + k  action small(k) = k < 2
  action go(k: int): bool = %s
  action historyStep = { nondet k = Set(1, 2).oneOf() go(k) }
}`
	for _, c := range []struct{ body, want, mistake string }{
		{"all { inner(k), other' = 0 }", `"with": {"k": 2}, "refused": ["inner"]}}`, ""},
		// A condition with the comment gives the step no name, also if it is an action.
		{"any { all {\n//goint:refuses large\n small(k), inner(k), other' = 0 }, all { k > 5, n' = 0, other' = 0 } }", `{"action": "inner", "with": {"k": 2}, "refused": ["inner", "large"]}`, ""},
		// Something else allows the call. The first condition gives the step the name go.
		{"any { all { k > 0, inner(k), other' = 0 }, all { k == 2, n' = 5, other' = 0 } }", `"with": {"k": 2}}, "n": 5}`, ""},
		{"if (k > 0) any { all {\n//goint:refuses inner\n k < 2, n' = 0, other' = 0 }, all {\n//goint:refuses outer\n k < 2, n' = 0, other' = 0 } } else all { n' = n, other' = 0 }", `"refused": ["inner", "outer"]`, ""},
		{"all { if (k == 1) all { n' = 1 } else inner(k), other' = 0 }", `"refused": ["inner"]`, ""},
		// The first condition says why, so the second one need not have a value.
		{"all {\n//goint:refuses large\n k < 2,\n//goint:refuses place\n [0, 0][k] == 0, n' = k, other' = 0 }", `"refused": ["large"]`, ""},
		// Below a refusal, a mistake forbids nothing.
		{"all {\n//goint:refuses large\n k < 2,\n [0, 0][k] == 0, n' = k, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, if ([0, 0][k] == 0) n' = k else n' = 9, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, match [A(0), B][k] { | A(x) => n' = x | B => n' = k }, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"{ val x = [0, 0][k]\n all {\n//goint:refuses large\n k < 2, inner(x), other' = 0 } }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, { nondet j = Set([0, 1][k]).oneOf() n' = j }, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, { nondet j = Set(5).filter(x => k < 2).oneOf() n' = j }, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, { nondet j = Set(4, 5).oneOf() if ([7][(k - 1) * (5 - j)] == 7) n' = j else n' = 0 }, other' = 0 }", `"with": {"j": 5, "k": 2}, "refused": ["large"]`, ""},
		// What comes after still counts, here and around the call.
		{"all {\n//goint:refuses large\n k < 2, if ([0, 0][k] == 0) n' = k else n' = 9, k != 2, other' = 0 }", "", ""},
		{"all {\n//goint:refuses large\n k < 2, if ([0, 0][k] == 0) n' = k else n' = 9,\n//goint:refuses late\n k != 2, other' = 0 }", `"with": {"k": 2}, "refused": ["large", "late"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, given([0, 0][k] == 0, k, n' = k) }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, match [A(0), B][k] { | A(x) => all { k != 2, n' = x } | B => n' = k }, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, match [A(0), B][k] { | A(x) => all { x != 0, n' = x } | B => all { k != 2, n' = k } }, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses large\n k < 2, any { match [A(0), B][k] { | A(x) => place(x, k) | B => place(k, k) } }, other' = 0 }", `{"action": "place", "with": {"j": 2, "k": 2}, "refused": ["large"]}`, ""},
		{"all {\n//goint:refuses large\n k < 2, if ([0, 0][k] == 0) n' = k else all {\n//goint:refuses late\n k != 2, n' = 9 }, other' = 0 }", `"with": {"k": 2}, "refused": ["large", "late"]`, ""},
		// Each alternative calls an action, and none of these calls has all arguments.
		{"all {\n//goint:refuses large\n k < 2, any { { nondet j = Set(5).filter(x => k < 2).oneOf() place(j, k) }, { nondet j = Set([0, 1][k]).oneOf() place(k, j) } }, other' = 0 }", "", ""},
		// Another way can still allow the call, also with a choice that this one lacks.
		{"any { all {\n//goint:refuses large\n k < 2, { nondet j = Set(5).filter(x => k < 2).oneOf() n' = j }, other' = 0 }, { nondet j = Set(4).oneOf() all { n' = j, other' = 0 } } }", `"with": {"j": 4, "k": 2}}, "n": 4}`, ""},
		{"any { all {\n//goint:refuses large\n k < 2, if ([0, 0][k] == 0) n' = k else n' = 9, other' = 0 }, all { n' = 7, other' = 0 } }", `"with": {"k": 2}}, "n": 7}`, ""},
		// One that is false without a reason means that there is no such call.
		{"any { all {\n//goint:refuses large\n k < 2, k != 2, n' = k, other' = 0 }, all {\n//goint:refuses small\n k > 1, n' = 7, other' = 0 } }", `"with": {"k": 2}}, "n": 7}`, ""},
		// Something after the action can still forbid the step, and then there is no answer.
		{"all { {\n//goint:answer [7, 8][k]\n all { n' = k } }, k < 2, other' = 0 }", `"with": {"k": 1}, "answer": 8}`, ""},
		{"all { {\n//goint:answer [7, 8][k]\n all { n' = k } },\n//goint:refuses large\n k < 2, other' = 0 }", `"with": {"k": 2}, "refused": ["large"]`, ""},
		{"all {\n//goint:refuses place\n [0, 0][k] == 0, n' = k, other' = 0 }", "", "main.qnt:22:"},
		// The answer is a value in the state before, also below a refusal, where there is none.
		{"\n//goint:answer [7, 8][k]\n all {\n//goint:refuses large\n k < 2, n' = k, other' = 0 }", `"with": {"k": 1}, "answer": 8}`, ""},
		{"\n//goint:answer [7, 8][k]\n all { n' = k, other' = 0 }", "", "main.qnt:21:"},
		{"any {\n//goint:answer \"a\"\n all { k == 1, n' = k, other' = 0 },\n//goint:answer \"b\"\n all { k == 2, n' = k, other' = 0 } }", `"with": {"k": 2}, "answer": "b"}`, ""},
		// Nothing happens in a step that the code refuses, so an assignment need not have a value.
		{"all {\n//goint:refuses large\n k < 2, n' = [0, 0][k], other' = 0 }", `"refused": ["large"]`, ""},
		{"any {\n given(k == 1, k, n' = k), all { k == 9, n' = 9, other' = 9 } }", `"with": {"b": true, "v": 1}, "answer": 1}, "n": 1}`, ""},
		{"any {\n given(k == 1, k, n' = k), all { k == 9, n' = 9, other' = 9 } }", `"with": {"b": false, "v": 2}, "refused": ["b"]}`, ""},
		{"any {\n given(all { n' = 1, true }, k, n' = k), all { k == 9, n' = 9, other' = 9 } }", "", "main.qnt:21:2: [goint] //goint:refuses must stand above a condition"},
		{"any {\n given(k == 1, k + (n' = 1), n' = k), all { k == 9, n' = 9, other' = 9 } }", "", "main.qnt:"},
		{"\n//goint:answer given\n all { n' = k, other' = 0 }", "", "an operator is no value"},
		{"\n//goint:answer (x => x)\n all { n' = k, other' = 0 }", "", "main.qnt:21:"},
		{"\n//goint:answer x => x\n all { n' = k, other' = 0 }", "", "main.qnt:21:"},
		{"\n//goint:answer Nat\n all { n' = k, other' = 0 }", "", "main.qnt:21:16: "},
		{"\n//goint:answer enabled(n' = 1)\n all { n' = k, other' = 0 }", "", "main.qnt:21:"},
		{"\n//goint:answer next(n)\n all { n' = k, other' = 0 }", "", "main.qnt:21:"},
		{"\n//goint:answer 1.to(2)\n all { n' = k, other' = 0 }", `"answer": [1, 2]`, ""},
		{"\n//goint:answer 1\n all {\n//goint:answer 2\n all { n' = k }, other' = 0 }", "", "main.qnt:21:16: [goint] the step has another answer already"},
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
		if c.want == "" && strings.Contains(string(d.JSON), "refused") {
			t.Errorf("%s: there is no such call, but\n%s", c.body, d.JSON)
		}
	}
}

// TestUnclearAnswer has a call with two answers.
func TestUnclearAnswer(t *testing.T) {
	const text = "module main {\n  var n: int\n  action init = n' = 0\n  action go = any {\n//goint:answer 1\n all { n' = 1 - n },\n//goint:answer %d\n all { n' = 1 - n } }\n  action step = go\n}"
	for second, want := range map[int]bool{1: false, 2: true} {
		for _, sampled := range []bool{false, true} {
			d, err := makeMarked(t, fmt.Sprintf(text, second), sampled)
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
	// Without any of these names, the message has the ones that everybody uses.
	for text, want := range map[string]string{"action init = n' = 1": "step", "action step = n' = 1": "init"} {
		if _, err := makeText(t, "module main {\n  var n: int\n  "+text+"\n}", true); err == nil || !strings.HasSuffix(err.Error(), "no definition action "+want) {
			t.Errorf("only %s: got %v", text, err)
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
	// with is the argument that the call has.
	with    int
	reasons []string
	// j is a choice, if there is one. It is partial without it.
	j       string
	partial bool
	// answer is mistake if it has no value.
	answer string
}

const mistake = "no value"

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
	switch r.IntN(12) {
	case 0:
		return testCond{fmt.Sprintf("a == %d", n), func(w world) (bool, error) { return w.a == n, nil }}
	case 1:
		return testCond{fmt.Sprintf("b != %d", n), func(w world) (bool, error) { return w.b != n, nil }}
	case 2:
		return testCond{"a <= i or b == 2", func(w world) (bool, error) { return w.a <= w.i || w.b == 2, nil }}
	case 3:
		return inList
	case 4:
		// The definition does not need the argument that can have a mistake.
		return ifInList("near([1, 0][b], i)", func(w world) bool { return w.i < 1 })
	case 5:
		// This one is large enough that goint keeps its values.
		return ifInList("large([1, 0][b], i)", func(w world) bool { return w.i > 0 })
	case 6:
		// goint evaluates this once for each state.
		return ifInList("atB", func(world) bool { return true })
	case 7:
		// goint writes this call out, since it gets an operator.
		return ifInList("by([1, 0][b], i, x => x > 0)", func(w world) bool { return w.i > 0 })
	}
	return testCond{"i == 0", func(w world) (bool, error) { return w.i == 0, nil }}
}

// inList fails if there is no such place.
var inList = testCond{"[1, 0][b] == i", func(w world) (bool, error) {
	if w.b > 1 {
		return false, errWorld
	}
	return 1-w.b == w.i, nil
}}

const testDefs = ` pure def near(v: int, k: int): bool = k < 1
 pure def large(v: int, k: int): bool = 1.to(3).map(e => e + v).fold(0, (s, e) => s + k * (e + 1)) > 0
 pure def by(v: int, k: int, is: int => bool): bool = is(k)
 val atB = near([1, 0][b], 0)
`

// ifInList is a condition that has the same mistake as inList.
func ifInList(text string, is func(w world) bool) testCond {
	return testCond{text, func(w world) (bool, error) {
		if w.b > 1 {
			return false, errWorld
		}
		return is(w), nil
	}}
}

// guard is a condition of an action, sometimes with a reason to refuse.
func guard(r *rand.Rand) act { return reasonFor(r, randomCond(r)) }

func reasonFor(r *rand.Rand, c testCond) act {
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
		case err != nil && len(w.reasons) > 0:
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

// body is an action that sets both variables, in one or more ways. b stays below mod.
func body(r *rand.Rand, mod, depth int) act {
	var out act
	switch k := r.IntN(7); {
	case depth == 0 || k == 0:
		x, y := r.IntN(3), r.IntN(3)
		out = act{fmt.Sprintf("all { a' = %d, b' = (b + %d) %% %d }", x, y, mod), func(w world) ([]world, error) {
			w.nextA, w.nextB = x, (w.b+y)%mod
			return []world{w}, nil
		}}
	case k == 1:
		c, x, y := randomCond(r), body(r, mod, depth-1), body(r, mod, depth-1)
		out = act{"if (" + c.text + ") " + x.text + " else " + y.text, func(w world) ([]world, error) {
			ok, err := c.is(w)
			switch {
			case err != nil && len(w.reasons) > 0:
				// Nothing can fail there any more.
				xs, _ := x.run(w)
				ys, _ := y.run(w)
				return append(xs, ys...), nil
			case err != nil:
				return nil, err
			case ok:
				return x.run(w)
			}
			return y.run(w)
		}}
	case k == 2:
		x, y := body(r, mod, depth-1), body(r, mod, depth-1)
		out = act{"any { " + x.text + ", " + y.text + " }", func(w world) ([]world, error) {
			xs, err := x.run(w)
			if err != nil {
				return nil, err
			}
			ys, err := y.run(w)
			return append(xs, ys...), err
		}}
	case k == 3:
		// The mistake in a definition counts where something uses it.
		name := fmt.Sprintf("v%d", depth)
		g := reasonFor(r, testCond{name + " == i", inList.is})
		x := all(guard(r), g, body(r, mod, depth-1))
		out = act{"{\nval " + name + " = [1, 0][b]\n" + x.text + " }", x.run}
	default:
		parts := []act{guard(r), body(r, mod, depth-1)}
		if r.IntN(2) == 0 {
			parts = append(parts, guard(r))
		}
		out = all(parts...)
	}
	if r.IntN(5) > 0 {
		return out
	}
	n, fails := r.IntN(2), r.IntN(8) == 0
	text := fmt.Sprintf("a + i * %d", n)
	if fails {
		text = "[" + text + ", 9][b]"
	}
	return act{"{\n//goint:answer " + text + "\n" + out.text + " }", func(w world) ([]world, error) {
		worlds, err := out.run(w)
		for i, w := range worlds {
			switch {
			case w.answer != "" || fails && w.b > 1:
				worlds[i].answer = mistake
			case fails && w.b == 1:
				worlds[i].answer = "9"
			default:
				worlds[i].answer = fmt.Sprint(w.a + w.i*n)
			}
		}
		return worlds, err
	}}
}

// choice puts a choice around an action. The set is empty for b == 0, and a mistake for b == 2.
func choice(x act, never bool) act {
	cond := ""
	if never {
		// It is false for each choice. Without one, it has a mistake, but not for each element.
		cond = "Set(0, 1).forall(x => x != i and x != j), "
	}
	return act{"{ nondet j = [Set(), Set(0, 1)][b].oneOf()\n all { j != i, " + cond + x.text + " } }", func(w world) (out []world, err error) {
		switch {
		case w.b != 1 && len(w.reasons) > 0:
			w.partial = true
			return x.run(w)
		case w.b == 2:
			return nil, errWorld
		case w.b == 0 || never:
			return nil, nil
		}
		w.j = fmt.Sprintf(", %d", 1-w.i)
		return x.run(w)
	}}
}

// twoChoices can do the same with and without a choice, and with one that can lack a value.
func twoChoices(r *rand.Rand, mod int) act {
	x, y, z := choice(body(r, mod, 1), r.IntN(3) == 0), body(r, mod, 1), body(r, mod, 1)
	always := act{"{ nondet j = Set(0, 1).oneOf()\n all { j != i, " + y.text + " } }", func(w world) ([]world, error) {
		w.j = fmt.Sprintf(", %d", 1-w.i)
		return y.run(w)
	}}
	g, h, k := guard(r), guard(r), guard(r)
	parts := []act{all(g, x), all(h, always), all(k, z)}
	return act{"any { " + parts[0].text + ", " + parts[1].text + ", " + parts[2].text + " }", func(w world) (out []world, err error) {
		for _, p := range parts {
			more, err := p.run(w)
			if err != nil {
				return nil, err
			}
			out = append(out, more...)
		}
		return out, nil
	}}
}

// argued calls an action with an argument that can have a mistake. Another condition comes after the call.
func argued(name string, x, before, after act) act {
	return act{all(before, act{text: name + "([1, 0][b])"}, after).text, func(w world) (out []world, err error) {
		worlds, err := before.run(w)
		for _, w := range worlds {
			if w.b > 1 && len(w.reasons) > 0 {
				// Nobody can make this call.
				continue
			}
			if w.b > 1 {
				return nil, errWorld
			}
			i := w.i
			w.i, w.with = 1-w.b, 1-w.b
			called, err := x.run(w)
			if err != nil {
				return nil, err
			}
			for _, w := range called {
				w.i = i
				more, err := after.run(w)
				if err != nil {
					return nil, err
				}
				out = append(out, more...)
			}
		}
		return out, err
	}}
}

// callsIn returns the steps from a state of a slow evaluator, as texts.
func callsIn(steps map[string][]act, a, b int) ([]string, error) {
	var out []string
	for name, acts := range steps {
		allowed, refused, partial := map[string]bool{}, map[string][]string{}, map[string]bool{}
		for i := range 2 {
			for _, x := range acts {
				worlds, err := x.run(world{a: a, b: b, i: i, with: i})
				if err != nil {
					return nil, err
				}
				for _, w := range worlds {
					call := fmt.Sprintf("%s(%d%s)", name, w.with, w.j)
					if len(w.reasons) > 0 {
						refused[call] = append(refused[call], w.reasons...)
						partial[call] = partial[call] || w.partial
						continue
					}
					if w.answer == mistake {
						return nil, errWorld
					}
					allowed[call] = true
					out = append(out, fmt.Sprintf("%s to %d, %d, answer %s", call, w.nextA, w.nextB, w.answer))
				}
			}
		}
		for call, reasons := range refused {
			ok := allowed[call]
			for a := range allowed {
				ok = ok || partial[call] && strings.HasPrefix(a, strings.TrimSuffix(call, ")")+",")
			}
			if slices.Sort(reasons); !ok {
				out = append(out, fmt.Sprintf("%s refused %q", call, slices.Compact(reasons)))
			}
		}
	}
	slices.Sort(out)
	return slices.Compact(out), nil
}

// TestRefusalsByRule compares the steps of random specs with those of a slow evaluator that has nothing in common with goint.
func TestRefusalsByRule(t *testing.T) {
	var refusals, answers, mistakes int
	for seed := range uint64(4000) {
		r := rand.New(rand.NewPCG(seed, 50))
		// With 2, b is always a place in the lists, so there is no mistake.
		mod := 2 + r.IntN(2)
		in := body(r, mod, 2)
		switch r.IntN(6) {
		case 0, 1:
			in = choice(in, r.IntN(3) == 0)
		case 2, 3:
			in = twoChoices(r, mod)
		}
		p, q := all(guard(r), guard(r), in), body(r, mod, 3)
		// The second way to the same action can have a condition around it.
		around := all(guard(r), act{"p(i)", p.run}, guard(r))
		other := act{"q(i)", q.run}
		if r.IntN(2) == 0 {
			other = argued("q", q, guard(r), guard(r))
		}
		text := "module main {\n var a: int\n var b: int\n" + testDefs + " action historyInit = all { a' = 0, b' = 0 }\n action p(i: int): bool = " + p.text + "\n action q(i: int): bool = " + q.text +
			"\n action historyStep = {\n nondet i = Set(0, 1).oneOf()\n any { p(i), q(i), " + around.text + ", " + other.text + " }\n }\n}"
		read := func(string) ([]byte, error) { return []byte(text), nil }
		plain, err := resolve.LoadWith("main.qnt", read)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, text)
		}
		if _, err := mutant.ReadAll(plain); err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, text)
		}
		marked, err := resolve.LoadWith("main.qnt", mutant.WithMarks(read, nil))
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
		steps := map[string][]act{"p": {p, around}, "q": {q, other}}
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
				call := fmt.Sprintf("%s(%v", c.Action, c.Data[0].Value)
				if len(c.Data) > 1 {
					call += fmt.Sprintf(", %v", c.Data[1].Value)
				}
				call += ")"
				if len(c.Refused) > 0 {
					refusals++
					if next[k] != state || c.Answer != nil {
						t.Fatalf("seed %d: %v is refused, and does something\n%s", seed, c, text)
					}
					got = append(got, fmt.Sprintf("%s refused %q", call, c.Refused))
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
				got = append(got, fmt.Sprintf("%s to %v, %v, answer %s", call, to["a"], to["b"], answer))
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
			var to [2]int
			if _, rest, ok := strings.Cut(c, " to "); ok {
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

// makeMarked makes the histories of a spec from all of its steps, or from random runs.
func makeMarked(t *testing.T, text string, sampled bool) (*Data, error) {
	t.Helper()
	o := Options{File: "main.qnt", Module: "main", Histories: true, Read: func(string) ([]byte, error) { return []byte(text), nil }, MaxSteps: 300}
	if sampled {
		o.MaxStates, o.Sample = 1, true
	}
	d, err := Make(t.Context(), o)
	if err == nil && sampled != strings.Contains(string(d.JSON), `"sample"`) {
		t.Errorf("random runs: %v, but got %.80s", sampled, d.JSON)
	}
	return d, err
}

// TestIdleMarks has comments that do nothing. Without a note, somebody would think that the histories test them.
func TestIdleMarks(t *testing.T) {
	const text = `module main { type T = A | B
  var n: int
  action init = n' = 0
  def small(k) = all {
    //goint:refuses small
    k < 2,
    k > 0,
  }
  action more = n < 2
  action go(k: int): bool = all {
    //goint:refuses large
    k < 2,
    %s
    n' = 1 - n,
  }
  action step = { nondet k = Set(1, 2).oneOf() go(k) }
}`
	const idle, others = "goint found no call that the code must refuse because of these //goint:refuses: ", "no history has a call that only one of these conditions forbids, since they have no //goint:refuses: "
	for _, c := range []struct {
		part string
		want []string
	}{
		{"", nil},
		// It is always true.
		{"//goint:refuses never\nn < 9,", []string{idle + "main.qnt:14"}},
		// A condition below forbids the call.
		{"//goint:refuses odd\nk != 5,\nk != 2,\n//goint:refuses\nn == n,", []string{idle + "main.qnt:12, 14, 17", others + "main.qnt:15"}},
		// An all that is only a value refuses nothing.
		{"small(k) or true,", []string{idle + "main.qnt:6", others + "main.qnt:13"}},
		{"if (small(k)) true else true,", []string{idle + "main.qnt:6", others + "main.qnt:13"}},
		// Each of these is a condition, too.
		{"more,", []string{others + "main.qnt:9"}},
		{"any { n < 2, n > 5 },", []string{others + "main.qnt:13"}},
		{"match (if (n < 5) A else B) { | A => n < 3 | B => n < 4 },", []string{others + "main.qnt:13"}},
		{"{ nondet j = Set(1).oneOf()\n j > 0 },", []string{others + "main.qnt:14"}},
	} {
		for _, sampled := range []bool{false, true} {
			d, err := makeMarked(t, fmt.Sprintf(text, c.part), sampled)
			if err != nil {
				t.Errorf("%s: %v", c.part, err)
				continue
			}
			if !slices.Equal(d.Notes, c.want) {
				t.Errorf("%s, random runs: %v: got the notes %q, want %q", c.part, sampled, d.Notes, c.want)
			}
		}
	}
}

// TestIdleLines has places in two files, and two on one line.
func TestIdleLines(t *testing.T) {
	files := map[string]string{
		"dir/main.qnt": "module main {\n import lib.* from \"./lib\"\n action init = n' = 0\n action step = all {\n //goint:refuses a\n n < 9,\n n < 8, n < 7,\n turn }\n}",
		"dir/lib.qnt":  "module lib {\n var n: int\n action turn = all {\n n < 6,\n n < 5,\n n' = 1 - n }\n}",
	}
	d, err := Make(t.Context(), Options{File: "dir/main.qnt", Module: "main", Histories: true, Read: func(path string) ([]byte, error) { return []byte(files[filepath.ToSlash(path)]), nil }})
	if err != nil {
		t.Fatal(err)
	}
	if got := filepath.ToSlash(strings.Join(d.Notes, "\n")); !strings.HasSuffix(got, "refuses: dir/main.qnt:6\nno history has a call that only one of these conditions forbids, since they have no //goint:refuses: dir/lib.qnt:4, 5, and dir/main.qnt:7") {
		t.Errorf("got the notes\n%s", got)
	}
}

// TestOnlyRefusals has a model whose every call is refused, so that a test would test nothing.
func TestOnlyRefusals(t *testing.T) {
	const text = "module main {\n  var n: int\n  action init = n' = 0\n  action step = all {\n//goint:refuses never\n n > 0, n' = 1 }\n}"
	for _, sampled := range []bool{false, true} {
		if _, err := makeMarked(t, text, sampled); err == nil || !strings.Contains(err.Error(), "step allows no step") {
			t.Errorf("random runs: %v: got %v", sampled, err)
		}
	}
}

// TestFactsOfMarks has variables and choices with names that are also words for what the comments say. Each value of them counts.
func TestFactsOfMarks(t *testing.T) {
	const text = `module main {
  var VAR: int
  action init = VAR' = 0
  action step = {
    nondet CHOICE = Set(1, 2, 3).oneOf()
    //goint:answer 3 - VAR
    all {
      //goint:refuses the first
      CHOICE != 1,
      //goint:refuses the second
      CHOICE != 2 or VAR != 2,
      VAR' = CHOICE,
    }
  }
}`
	// Here, the variable can have the reasons as its value.
	const reasons = `module main {
  var VAR: Set[str]
  action init = VAR' = Set()
  action step = {
    nondet CHOICE = Set(1, 2, 3).oneOf()
    all {
      //goint:refuses the first
      CHOICE != 1 or VAR == Set(),
      VAR' = if (CHOICE == 2) Set("the first") else Set(),
    }
  }
}`
	histories := func(text, variable, choice string) string {
		t.Helper()
		d, err := makeMarked(t, strings.NewReplacer("VAR", variable, "CHOICE", choice).Replace(text), false)
		if err != nil {
			t.Fatal(err)
		}
		return string(d.JSON)
	}
	d := histories(text, "n", "k")
	for _, call := range []string{`{"k": 2}, "answer": 3}`, `{"k": 3}, "answer": 3}`, `{"k": 3}, "answer": 1}`, `{"k": 2}, "answer": 0}`, `{"k": 3}, "answer": 0}`, `{"k": 2}, "refused": ["the second"]}`} {
		if !strings.Contains(d, `"with": `+call) {
			t.Errorf("no %s in\n%s", call, d)
		}
	}
	// Without the names, all must be the same.
	plain := strings.NewReplacer(`"answer"`, "", `"refused"`, "", `"n"`, "", `"k"`, "").Replace
	for _, text := range []string{text, reasons} {
		want := plain(histories(text, "n", "k"))
		for _, name := range []string{"answer", "refused"} {
			for _, names := range [][2]string{{name, "k"}, {"n", name}} {
				if got := plain(histories(text, names[0], names[1])); got != want {
					t.Errorf("with the names %s, the histories are others:\n%s\nwant\n%s", names, got, want)
				}
			}
		}
	}
}

// TestReasons checks the reason that goint takes from a condition.
func TestReasons(t *testing.T) {
	const text = "module main {\n  var n: int\n  action init = n' = 0\n  action go(k: int): bool = all {\n//goint:refuses\n %s,\n n' = k }\n  action step = { nondet k = Set(-1, 1).oneOf() go(k) }\n}"
	for cond, want := range map[string]string{
		"k  >\n\t0":                "k > 0",
		"k > // not too\n 0":       "k > 0",
		"k /* the\n number */ > 0": "k > 0",
		"-k < 0":                   "-k < 0",
		"- k < 0":                  "- k < 0",
		"[k][0] > 0":               "[k][0] > 0",
		"{ k } > 0":                "{ k } > 0",
		"(if (k > 0) \"a  // b\" else \"\") != \"\"":     "(if (k > 0) \\\"a  // b\\\" else \\\"\\\") != \\\"\\\"",
		"all {\n//goint:refuses inner\n k > 0, k > -9 }": "all { k > 0, k > -9 }",
	} {
		d, err := makeMarked(t, fmt.Sprintf(text, cond), false)
		if err != nil {
			t.Errorf("%s: %v", cond, err)
			continue
		}
		if !strings.Contains(string(d.JSON), `"refused": ["`+want+`"]`) {
			t.Errorf("%s: no reason %s in\n%s", cond, want, d.JSON)
		}
	}
}

// TestRareRefusals has a hundred wrong calls for each right one. Random runs must still come somewhere.
func TestRareRefusals(t *testing.T) {
	const text = `module main {
  var n: int
  action init = n' = 0
  action add(k: int): bool = all {
    //goint:refuses wrong
    k == n,
    n' = n + 1,
  }
  action step = { nondet k = 0.to(99).oneOf() add(k) }
}`
	d, err := makeMarked(t, text, true)
	if err != nil {
		t.Fatal(err)
	}
	refused, all := strings.Count(string(d.JSON), `"refused"`), strings.Count(string(d.JSON), `"step"`)
	if !strings.Contains(string(d.JSON), `"n": 15`) || refused < all/10 || refused > all/2 {
		t.Errorf("%d of %d steps are refused:\n%s", refused, all, d.JSON)
	}
}

// TestLostReasons has more reasons than the histories have steps.
func TestLostReasons(t *testing.T) {
	var conds strings.Builder
	for i := range 100 {
		fmt.Fprintf(&conds, "//goint:refuses r%03d\nk != %d,\n", i, i)
	}
	text := "module main {\n var n: int\n action init = n' = 0\n action go(k: int): bool = all {\n" + conds.String() + "n' = 1 - n }\n" + `
  action big(j: int): bool = n' = n
  // Nothing allows it, so it is not possible.
  action never = all {
//goint:refuses never
    n > 5, n' = n }
  // The code must refuse most calls of go, and half of those of rare. The others are two of two thousand that are possible.
  action rare(k: int): bool = all {
//goint:refuses odd
    k == 0, n' = n }
  action step = any { { nondet k = 0.to(100).oneOf() go(k) }, { nondet j = 1.to(2000).oneOf() big(j) }, never, { nondet k = Set(0, 1).oneOf() rare(k) } }
}`
	d, err := makeMarked(t, text, true)
	if err != nil {
		t.Fatal(err)
	}
	const note = "the code must refuse calls for these reasons, but no history has such a call: "
	if len(d.Notes) != 2 || d.Notes[0] != "these actions were possible, but no history has them: rare" || !strings.HasPrefix(d.Notes[1], note) {
		t.Fatalf("got the notes %q", d.Notes)
	}
	lost := strings.Split(strings.TrimPrefix(d.Notes[1], note), ", ")
	for i := range 100 {
		reason := fmt.Sprintf("r%03d", i)
		if has := strings.Contains(string(d.JSON), `"`+reason+`"`); has == slices.Contains(lost, reason) {
			t.Errorf("a history has %s: %v, and the note says the same", reason, has)
		}
	}
}

// TestManyRefusals has a state with eight million calls that the code must refuse. goint must end soon when it has to.
func TestManyRefusals(t *testing.T) {
	const text = `module main {
  var n: int
  action init = n' = 0
  action go(a: int, b: int, c: int): bool = all {
    //goint:refuses closed
    n > 0,
    n' = n,
  }
  action step = { nondet a = 1.to(200).oneOf() nondet b = 1.to(200).oneOf() nondet c = 1.to(200).oneOf() go(a, b, c) }
}`
	o := Options{File: "main.qnt", Module: "main", Histories: true, Read: func(string) ([]byte, error) { return []byte(text), nil }, MaxHeap: 200 << 20}
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	_, err := Make(t.Context(), o)
	runtime.ReadMemStats(&after)
	// All calls need more than 9 GB.
	if l := (*LimitError)(nil); !errors.As(err, &l) || after.TotalAlloc-before.TotalAlloc > 3<<30 {
		t.Errorf("got %v after %d MB", err, (after.TotalAlloc-before.TotalAlloc)>>20)
	}
}

// TestMistakeWithManyWorkers has a mistake in an answer, in the last of many states. What counts is the mistake, and not that the other goroutines had to stop.
func TestMistakeWithManyWorkers(t *testing.T) {
	const text = `module main {
  var n: int
  action init = n' = 0
  action step = { nondet k = 0.to(300).oneOf()
    // Many states have a mistake, each at the end of much work. So another worker is busy when the first one finds it.
    //goint:answer if (n > 0 and k == 300) [0][k + 1] else 0
    n' = k }
}`
	for range 20 {
		if _, err := makeMarked(t, text, false); err == nil || !strings.Contains(err.Error(), "main.qnt:6") {
			t.Fatalf("got %v", err)
		}
	}
}

// TestMistakeInRandomRuns has a definition with a mistake. It is none below a refusal, but must be one in the other alternative of the same state, whichever comes first.
func TestMistakeInRandomRuns(t *testing.T) {
	const text = `module main {
  var n: int
  pure def near(v, k) = k < 100
  val bad = near([0, 0][n], n)
  action a(k: int): bool = all {
    //goint:refuses large
    k < 1,
    bad,
    n' = n + 1,
  }
  action b(k: int): bool = all { bad, n' = n + k }
  action init = n' = 0
  action step = { nondet k = Set(0, 1).oneOf() any { %s } }
}`
	for _, order := range []string{"a(k), b(k)", "b(k), a(k)"} {
		if _, err := makeMarked(t, fmt.Sprintf(text, order), true); err == nil || !strings.Contains(err.Error(), "main.qnt:4:") {
			t.Errorf("any { %s }: got %v", order, err)
		}
	}
}

// TestManyUnknown has many conditions without a value, one after another. All ways lead to the same call, so the time must not double with each of them.
func TestManyUnknown(t *testing.T) {
	var vars, start, lines strings.Builder
	for i := range 40 {
		fmt.Fprintf(&vars, "  var v%d: int\n", i)
		fmt.Fprintf(&start, "v%d' = 0, ", i)
		if i%2 == 0 {
			fmt.Fprintf(&lines, "    if (place[k] == A) { val x = k v%d' = x } else all { v%[1]d' = 1 },\n", i)
		} else {
			fmt.Fprintf(&lines, "    match place[k] { | A => v%d' = 1 | B => v%[1]d' = 0 },\n", i)
		}
	}
	text := "module main {\n  type T = A | B\n" + vars.String() + "  val place = [A, B]\n  action init = all { " + start.String() + "}\n" +
		"  action go(k) = all {\n//goint:refuses large\n    k < 2,\n" + lines.String() + "  }\n  action step = { nondet k = Set(1, 2).oneOf() go(k) }\n}"
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	d, err := Make(ctx, Options{File: "main.qnt", Module: "main", Histories: true, Read: func(string) ([]byte, error) { return []byte(text), nil }})
	if err != nil || !strings.Contains(string(d.JSON), `"with": {"k": 2}, "refused": ["large"]`) {
		t.Errorf("got %v, %v", d, err)
	}
}

// TestHugeArguments has refused calls with sets that nobody can write or compare. That is a mistake in the spec.
func TestHugeArguments(t *testing.T) {
	for _, calls := range []string{"take(if (k < 2) Set(1) else Int, k)", "take(if (k < 2) Set(1) else 0.to(2^31), k)", "any { take(if (k < 2) Set(1) else Int, k), take(if (k < 2) Set(1) else Nat, k) }"} {
		text := "module main {\n  var n: int\n  action init = n' = 0\n  action take(s, k) = all {\n//goint:refuses large\n    k < 2, n' = k }\n  action step = { nondet k = Set(1, 2).oneOf() " + calls + " }\n}"
		for _, sampled := range []bool{false, true} {
			if _, err := makeMarked(t, text, sampled); err == nil || !strings.Contains(err.Error(), "too many elements") {
				t.Errorf("%s, random runs: %v: got %v", calls, sampled, err)
			}
		}
	}
}

// TestLimitWithoutSteps has room for one step only, and the code must refuse most calls. This is no model without steps.
func TestLimitWithoutSteps(t *testing.T) {
	const text = `module main {
  var n: int
  action init = n' = 0
  action step = { nondet k = 0.to(5).oneOf()
    all {
      //goint:refuses wrong
      k == n or k == 1,
      n' = n + 1 } }
}`
	for limit := range 5 {
		d, err := Make(t.Context(), Options{File: "main.qnt", Module: "main", Histories: true, Read: func(string) ([]byte, error) { return []byte(text), nil }, MaxStates: 2, MaxSteps: limit + 1, Sample: true})
		if err != nil || !strings.Contains(string(d.JSON), `"step"`) {
			t.Errorf("with %d steps: %v", limit+1, err)
		}
	}
}

// TestReadsOfAnswers has a variable that only an answer reads. What it was before a step matters then.
func TestReadsOfAnswers(t *testing.T) {
	d, err := makeMarked(t, "module main {\n var n: int\n action init = n' = 0\n action step = { nondet k = 0.to(5).oneOf()\n//goint:answer n > 9\n n' = k }\n}", false)
	if err != nil {
		t.Fatal(err)
	}
	pairs := map[[2]string]bool{}
	for history := range strings.SplitSeq(string(d.JSON), "[{") {
		before := "0"
		for line := range strings.Lines(history) {
			if _, k, ok := strings.Cut(line, `{"k": `); ok {
				k = k[:1]
				pairs[[2]string{before, k}] = true
				before = k
			}
		}
	}
	if len(pairs) != 36 {
		t.Errorf("only %d of 36 pairs of a value before a step and a choice:\n%s", len(pairs), d.JSON)
	}
	// The same for random runs, where the comment can also be above an any or in one of its alternatives.
	for _, step := range []string{
		"{ nondet k = 0.to(5).oneOf()\n//goint:answer n > 9\n n' = k }",
		"\n//goint:answer n > 9\n any { n' = 1, n' = 2 }",
		"any { {\n//goint:answer n > 9\n n' = 1 }, n' = 2 }",
	} {
		text := "module main {\n var n: int\n action init = n' = 0\n action step = " + step + "\n}"
		p, err := resolve.LoadWith("main.qnt", mutant.WithMarks(func(string) ([]byte, error) { return []byte(text), nil }, nil))
		if err != nil {
			t.Fatal(err)
		}
		m, err := p.Main("main")
		if err != nil {
			t.Fatal(err)
		}
		program, err := compile.Module(p, m, []string{"init", "step"}, nil)
		if err != nil {
			t.Fatal(err)
		}
		if walks, err := check.NewWalks(program, nil, "step", new(atomic.Bool)); err != nil || !walks.Reads[0] {
			t.Errorf("for random runs, nobody reads the variable: %v\n%s", err, step)
		}
	}
}
