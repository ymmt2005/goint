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

// TestCheckSharesMemory checks that models that fit into the memory only one by one do not stop each other.
func TestCheckSharesMemory(t *testing.T) {
	const models = 6
	// Only as many as there are processors run at once, and a few of them do not need too much.
	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(models))
	var src, list strings.Builder
	list.WriteString("models:\n")
	for i := range models {
		// The states of each need about 65 MB.
		fmt.Fprintf(&src, `module m%d {
  var log: List[int]
  action init = log' = []
  action step = all { log.length() < 2800, log' = log.append(%d) }
  invariant short = log.length() < %d
}
`, i, i, 2801+i)
		fmt.Fprintf(&list, "  - module: m%d\n", i)
	}
	dir := tree(t, map[string]string{"m.qnt": src.String(), "goint.yaml": list.String()})
	// That is too much for all of them at once. On a busy computer, the garbage collector also counts some of the garbage, so there is room for that.
	code, stdout, stderr := goint(t, "check", dir, "--max-memory=0.3", "--run=holds")
	if code != 0 || strings.Count(stdout, "(2801 states)") != models {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
	// With far too little for a single one, all have to say so. goint notices this only when the garbage collector runs.
	code, stdout, stderr = goint(t, "check", dir, "--max-memory=0.02", "--run=holds")
	if code != exitNo || strings.Count(stdout, "[incomplete] The search stopped at --max-memory=0.02.") != models {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
}

// TestFirstTryEndsAtOnce checks that a model leaves all to its second try if the memory it shares is not enough. Alone, a property with too little costs the others nothing.
func TestFirstTryEndsAtOnce(t *testing.T) {
	var assumed []string
	for i := range 14 {
		assumed = append(assumed, fmt.Sprintf("(old %% %d == 1 leadsTo old %% %d == 2)", 17+i, 17+i))
	}
	// The table for large needs a single block of more than 2 GB, so it comes to the limit each time.
	dir := tree(t, map[string]string{"m.qnt": `module m {
  var n: int
  var old: int
  action init = all { n' = 0, old' = 0 }
  action step = all { n < 32000, n' = n + 1, old' = (n + 1) % 97 }
  temporal large = ` + strings.Join(assumed, " and ") + ` implies always(n == 5 implies eventually(n == 32000))
  temporal small = always(n <= 32000)
}`})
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
