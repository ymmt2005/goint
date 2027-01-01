package datafile

import (
	"context"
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
	"github.com/ymmt2005/goint/internal/specgen"
)

func makeText(t *testing.T, text string, histories bool) (*Data, error) {
	t.Helper()
	return Make(t.Context(), Options{File: "main.qnt", Module: "main", Histories: histories, Read: func(string) ([]byte, error) { return []byte(text), nil }})
}

func graphOf(t *testing.T, text string) *check.Graph {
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

// TestLongText checks that goint stops while it writes a long text of small values, however the spec makes it.
func TestLongText(t *testing.T) {
	// Each of these texts would have about 80 MB.
	const large = "1.to(10).map(i => (i, 1.to(1000000)))"
	const history = "module main {\n  var n: %s\n  action historyInit = n' = %s\n  action historyStep = n' = %s\n}"
	const set = "Set[(int, Set[int])]"
	for name, text := range map[string]string{
		"one table":         "module main {\n  pure val cases = " + large + "\n}",
		"several tables":    "module main {\n  pure val cases = { a: Set(1), b: " + large + " }\n}",
		"one case":          "module main {\n  pure val cases = [" + large + "]\n}",
		"the first state":   fmt.Sprintf(history, set, large, "Set()"),
		"a list of a state": fmt.Sprintf(history, "List["+set+"]", "["+large+"]", "[]"),
	} {
		// The rest needs less than this.
		o := Options{File: "main.qnt", Histories: strings.Contains(text, "history"), Read: func(string) ([]byte, error) { return []byte(text), nil }, MaxHeap: 200_000_000}
		if _, err := Make(t.Context(), o); !limited(err) {
			t.Errorf("%s: got %v, want the limit on the memory", name, err)
		}
	}

	// The writer stops at the first byte too much, and needs little more than the text until then.
	const most = 10_000_000
	v := graphOf(t, fmt.Sprintf(history, "Set[int]", "1.to(5000000).exclude(Set(7))", "Set()"))
	n, _ := v.Value(0, slices.Index(v.Vars, "n"))
	for name, write := range map[string]func(w *writer){
		"a value": func(w *writer) { w.value(n) },
		"runs": func(w *writer) {
			w.runs(v, v.Calls, v.Vars, []run{{[]uint32{0, 1}, []uint32{0}}})
		},
		// The graph has no such step, but the writer only needs the numbers.
		"a later state": func(w *writer) {
			w.runs(v, v.Calls, v.Vars, []run{{[]uint32{1, 0}, []uint32{0}}})
		},
	} {
		w := &writer{stop: func() error { return nil }, most: most}
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		_, err := w.text("", func() { write(w) })
		runtime.ReadMemStats(&after)
		if used := after.TotalAlloc - before.TotalAlloc; !limited(err) || used > 4*most {
			t.Errorf("%s: got %v after %d bytes", name, err, used)
		}
	}
}

// TestNewWriter checks each of the limits alone.
func TestNewWriter(t *testing.T) {
	ended, cancel := context.WithCancel(t.Context())
	cancel()
	for _, c := range []struct {
		ctx  context.Context
		heap uint64
		want error
	}{{t.Context(), 0, nil}, {t.Context(), 1 << 40, nil}, {t.Context(), 1, &LimitError{Limit: check.HeapLimit}}, {ended, 0, context.Canceled}, {ended, 1 << 40, context.Canceled}} {
		w, end := newWriter(c.ctx, Options{MaxHeap: c.heap})
		if err := w.stop(); fmt.Sprint(err) != fmt.Sprint(c.want) || w.most != c.heap/3 {
			t.Errorf("with a heap of %d: got %v and %d bytes, want %v", c.heap, err, w.most, c.want)
		}
		end()
	}
}

// limited reports whether an error says that goint stopped at the limit on the memory.
func limited(err error) bool {
	var l *LimitError
	return errors.As(err, &l) && l.Limit == check.HeapLimit
}

// TestWriter checks that the parts of a text come together right, for values around the size of a part, and that the limit is exact.
func TestWriter(t *testing.T) {
	never := func() error { return nil }
	for _, size := range []int{0, 1, partSize - 3, partSize - 2, partSize - 1, partSize, partSize + 1, 2 * partSize, 5*partSize + 7} {
		var want strings.Builder
		write := func(w *writer) func() {
			return func() {
				want.Reset()
				for i := range 4 {
					long := strings.Repeat(strconv.Itoa(i), size)
					w.put("<")
					w.add([]byte(long))
					w.string(long)
					w.put(">")
					fmt.Fprintf(&want, "<%s%q>", long, long)
				}
			}
		}
		w := &writer{stop: never}
		got, err := w.text("", write(w))
		if err != nil || string(got) != want.String() {
			t.Errorf("size %d: the text is wrong, %v", size, err)
		}
		for most, ok := range map[int]bool{len(got): true, len(got) - 1: false} {
			w := &writer{stop: never, most: uint64(most)}
			if _, err := w.text("", write(w)); (err == nil) != ok {
				t.Errorf("size %d, %d bytes with the limit %d: got %v", size, len(got), most, err)
			}
		}
	}
}

// countdown is a context that ends when somebody has looked at it so many times.
type countdown struct {
	context.Context
	left atomic.Int64
}

func (c *countdown) Err() error {
	if c.left.Add(-1) < 0 {
		return context.Canceled
	}
	return nil
}

// TestInterrupted ends the context at each point where goint looks at it, up to the last one. No point may give data.
func TestInterrupted(t *testing.T) {
	// With several workers, the number of looks depends on chance.
	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(1))
	text := strings.Replace(longPairs(200), "  action go", "  //goint:mutant never\n  //@breaks small\n  //@- n + 1\n  //@+ 1 + n\n  action go", 1)
	const most = 1 << 40
	o := Options{File: "main.qnt", Histories: true, Read: func(string) ([]byte, error) { return []byte(text), nil }}
	after := func(looks int64) (*Data, int64, error) {
		c := &countdown{Context: t.Context()}
		c.left.Store(looks)
		d, err := Make(c, o)
		return d, looks - c.left.Load(), err
	}
	d, looks, err := after(most)
	if err != nil {
		t.Fatal(err)
	}
	// It looks at each part of the text.
	if parts := int64(len(d.JSON) / partSize); parts < 3 || looks < parts {
		t.Errorf("only %d looks for %d parts", looks, parts)
	}
	for n := range looks {
		if d, _, err := after(n); err != context.Canceled {
			t.Errorf("at look %d of %d: got %v, %v", n, looks, d != nil, err)
		}
	}
	if _, _, err := after(looks); err != nil {
		t.Errorf("after the last look: got %v", err)
	}
	t.Logf("%d looks", looks)
}

// TestOtherSpelling has the same model twice: with another order of the variables, actions and alternatives, and with variables from other modules, whose names come in another order. The files must be the same, so that they do not
// change when somebody only moves something.
func TestOtherSpelling(t *testing.T) {
	const one = `module main {
  var a: int
  var b: int
  action right(by: int): bool = all { a + by <= 4, a' = a + by, b' = b }
  action up = all { b < 4, a' = a, b' = b + 1 }
  action back = all { a == 4, b == 4, a' = 0, b' = 0 }
  action historyInit = all { a' = 0, b' = 0 }
  action historyStep = { nondet by = Set(1, 2).oneOf() any { right(by), up, back } }
}`
	const other = `module of_b { var b: int }
module of_a { var a: int }
module main {
  import of_b.*
  import of_a as z
  action back = all { b == 4, z::a == 4, b' = 0, z::a' = 0 }
  action up = all { b < 4, b' = 1 + b, z::a' = z::a }
  action historyStep = any { back, up, { nondet by = Set(2, 1).oneOf() right(by) }, up }
  action right(by: int): bool = all { b' = b, z::a + by <= 4, z::a' = z::a + by }
  action historyInit = all { z::a' = 0, b' = 0 }
}`
	for _, limit := range []int{0, 20} {
		var got []string
		for _, text := range []string{one, other} {
			d, err := Make(t.Context(), Options{File: "main.qnt", Module: "main", Histories: true, MaxSteps: limit, Read: func(string) ([]byte, error) { return []byte(text), nil }})
			if err != nil {
				t.Fatal(err)
			}
			got = append(got, string(d.JSON))
		}
		if got[0] != got[1] {
			t.Errorf("with the limit %d, another spelling gives other histories:\n%s\nand\n%s", limit, got[0], got[1])
		}
	}
}

// TestSameHistories checks that the number of workers changes nothing, also not in the note about a call that can lead to different states. In the last spec, each state has such a call.
func TestSameHistories(t *testing.T) {
	const text = `module main {
  var at: int -> int
  action historyInit = at' = 1.to(4).mapBy(_ => 0)
  action historyStep = {
    nondet i = 1.to(4).oneOf()
    nondet n = Set(1, 2).oneOf()
    all { at.get(i) + n <= 5, at' = at.setBy(i, x => x + n) }
  }
}`
	const unclear = "module main {\n  var n: int\n  action go(k) = any { n' = n + 1, n' = n + 2 }\n  action historyInit = n' = 0\n  action historyStep = all { n < 3000, go(n) }\n}"
	for name, text := range map[string]string{"pairs": text, "unclear": unclear} {
		var want string
		for i, workers := range []int{1, 2, 3, 8, 16} {
			t.Run(name+"/"+strconv.Itoa(workers), func(t *testing.T) {
				defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(workers))
				d, err := makeText(t, text, true)
				if err != nil {
					t.Fatal(err)
				}
				if i == 0 {
					want = fmt.Sprintf("%s %q", d.JSON, d.Notes)
				}
				if fmt.Sprintf("%s %q", d.JSON, d.Notes) != want {
					t.Error("the histories or the notes differ from those with one worker")
				}
			})
		}
	}
}
