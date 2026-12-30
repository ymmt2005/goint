package main

import (
	"fmt"
	"path/filepath"
	"runtime"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

// tooLarge returns a module with two temporal properties. The table for large needs a single block of more than 2 GB, so with 1 GB it comes to the limit each time, no matter when the garbage
// collector runs. small needs nearly nothing.
func tooLarge(name string) string {
	var assumed []string
	for i := range 14 {
		assumed = append(assumed, fmt.Sprintf("(old %% %d == 1 leadsTo old %% %d == 2)", 17+i, 17+i))
	}
	return "module " + name + ` {
  var n: int
  var old: int
  action init = all { n' = 0, old' = 0 }
  action step = all { n < 32000, n' = n + 1, old' = (n + 1) % 97 }
  temporal large = ` + strings.Join(assumed, " and ") + ` implies always(n == 5 implies eventually(n == 32000))
  temporal small = always(n <= 32000)
}
`
}

// TestCheckTriesAgain checks that a model with too little memory gets a second try. Only that one has an answer for small: see TestFirstTryEndsAtOnce.
func TestCheckTriesAgain(t *testing.T) {
	// If goint check forgot the limit, the large models would take minutes and many gigabytes. So a small one shows first that it does not.
	dir := tree(t, map[string]string{"m.qnt": tiny, "goint.yaml": "models:\n  - module: m\n"})
	// goint knows how much is in use only after a collection. From here on, that is more than this limit, so it does not matter when the next one runs.
	runtime.GC()
	code, stdout, stderr := goint(t, "check", dir, "--max-memory=0.000001", "--run=holds")
	if code != exitNo || !strings.Contains(stdout, "[incomplete] The search stopped at --max-memory=1e-06.") {
		t.Fatalf("exit code %d\n%s%s", code, stdout, stderr)
	}
	// With only one, there would be no second try, since nothing else used the memory in the first.
	dir = tree(t, map[string]string{"a.qnt": tooLarge("a"), "b.qnt": tooLarge("b"), "goint.yaml": `models:
  - module: a
    temporal: [large, small]
  - module: b
    temporal: [large, small]
`})
	code, stdout, stderr = goint(t, "check", dir, "--max-memory=1", "--run=holds")
	if code != exitNo || strings.Count(stdout, "stopped at --max-memory=1: large\n") != 2 {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
}

// tiny is a module without temporal properties.
const tiny = `module m {
  var n: int
  action init = n' = 0
  action step = all { n < 9, n' = n + 1 }
  invariant small = n < 10
}`

// TestFullSearch checks that a model also asks for a second try if the search of its states comes to the limit, and not only a temporal property.
func TestFullSearch(t *testing.T) {
	dir := tree(t, map[string]string{"m.qnt": tiny})
	// As in TestCheckTriesAgain.
	runtime.GC()
	for heap, full := range map[uint64]bool{0: false, 1: true} {
		j := &job{v: verification{maxMemory: gigabyte, quiet: true}}
		j.v.target = target{file: filepath.Join(dir, "m.qnt"), main: "m", init: "init", step: "step", invariants: []string{"small"}}
		if a := j.run(t.Context(), heap, true); a.full != full || (a.problem != "") != full {
			t.Errorf("a heap of %d: %+v, want full to be %v", heap, a, full)
		}
	}
}

// TestFirstTryEndsAtOnce checks that a model leaves all to its second try if the memory it shares is not enough. Alone, a property with too little costs the others nothing.
func TestFirstTryEndsAtOnce(t *testing.T) {
	dir := tree(t, map[string]string{"m.qnt": tooLarge("m")})
	for shared, want := range map[bool]string{true: "--max-memory=1: large, small\n", false: "--max-memory=1: large\n"} {
		j := &job{v: verification{maxMemory: gigabyte, quiet: true}}
		j.v.target = target{file: filepath.Join(dir, "m.qnt"), main: "m", init: "init", step: "step", properties: []string{"large", "small"}}
		if a := j.run(t.Context(), gigabyte, shared); !a.full || !strings.Contains(a.output, want) {
			t.Errorf("shared is %v: %+v, want %q", shared, a, want)
		}
	}
}

// TestInOrder checks that whatever had too little memory runs a second time, that nothing else runs then, and that the answers come in order.
func TestInOrder(t *testing.T) {
	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(8))
	for _, n := range []int{0, 1, 2, 40} {
		var running, again atomic.Int32
		tries := make([]atomic.Int32, n)
		next := 0
		for i, try := range inOrder(n, func(i int, shared bool) (try int32, full bool) {
			try = tries[i].Add(1)
			if shared != (n > 1 && try == 1) {
				t.Errorf("try %d of %d: shared is %v", try, n, shared)
			}
			now := running.Add(1)
			defer running.Add(-1)
			if try > 1 {
				again.Store(int32(i) + 1)
				defer again.Store(0)
			}
			// The others get time to begin.
			time.Sleep(time.Duration(i%3) * time.Millisecond)
			if other := again.Load(); try > 1 && (now != 1 || running.Load() != 1) || other != 0 && other != int32(i)+1 {
				t.Errorf("%d of %d does not run alone in its second try", max(other-1, 0), n)
			}
			// The second try says so, too, if the memory is not even enough for one alone.
			return try, i%2 == 0
		}) {
			want := int32(1)
			if i%2 == 0 && n > 1 {
				want = 2
			}
			if i != next || try != want {
				t.Errorf("of %d: got number %d after %d tries, want number %d after %d", n, i, try, next, want)
			}
			next++
		}
		if next != n {
			t.Errorf("got %d answers, want %d", next, n)
		}
	}
}
