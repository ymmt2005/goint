package main

import (
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"strings"
	"testing"
	"time"
)

// growing are specs that would take all memory, since each state is larger than the one before.
var growing = map[string]string{
	"log": `module log {
  var log: List[int]
  action init = log' = []
  action step = log' = log.append(1)
  invariant short = log.length() < 1000000
}`,
	// This one makes much more garbage.
	"records": `module records {
  var log: List[{ who: str, i: int, seen: Set[int] }]
  action init = log' = []
  action step = { nondet i = 1.to(3).oneOf() log' = log.append({ who: "a", i: i, seen: Set(i, log.length()) }) }
  invariant short = log.length() < 1000000
}`,
}

func TestMaxMemory(t *testing.T) {
	// As in tuneGC. Without a limit, the heap could grow to five times of what is in use.
	defer debug.SetGCPercent(debug.SetGCPercent(400))
	before := debug.SetMemoryLimit(-1)
	file := ""
	for name, src := range growing {
		file = filepath.Join(t.TempDir(), name+".qnt")
		if err := os.WriteFile(file, []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
		debug.FreeOSMemory()
		var peak uint64
		done, ended := make(chan struct{}), make(chan struct{})
		go func() {
			defer close(ended)
			for {
				var m runtime.MemStats
				runtime.ReadMemStats(&m)
				peak = max(peak, m.Sys-m.HeapReleased)
				select {
				case <-done:
					return
				case <-time.After(5 * time.Millisecond):
				}
			}
		}()
		code, stdout, stderr := goint(t, "verify", file, "--max-memory=0.6")
		close(done)
		<-ended
		if code != exitIncomplete || !strings.HasPrefix(stdout, "[incomplete] The search stopped at --max-memory=0.6. No violation so far (") ||
			!strings.Contains(stdout, "grows without end") {
			t.Errorf("%s: exit code %d\n%s%s", name, code, stdout, stderr)
		}
		// It is about 0.55, and on a busy machine, the garbage collector can be late. Without the limit, it would be more than 1.5.
		if peak > 0.7*gigabyte {
			t.Errorf("%s: it needed %d bytes", name, peak)
		}
	}
	if after := debug.SetMemoryLimit(-1); after != before {
		t.Errorf("the limit is %d after the search, and was %d", after, before)
	}
	// GOMEMLIMIT is another default, and the flag comes before it.
	debug.SetMemoryLimit(0.1 * gigabyte)
	defer debug.SetMemoryLimit(before)
	for want, args := range map[string][]string{"0.1": nil, "0.2": {"--max-memory=0.2"}} {
		if _, stdout, _ := goint(t, append([]string{"verify", file}, args...)...); !strings.Contains(stdout, " stopped at --max-memory="+want+". ") {
			t.Errorf("%v with GOMEMLIMIT: %s", args, stdout)
		}
	}
	for _, bad := range []string{"-1", "x", "NaN", "4GB", "+Inf"} {
		if code, _, stderr := goint(t, "verify", file, "--max-memory="+bad); code != exitNoAnswer || !strings.Contains(stderr, "want a number of gigabytes") {
			t.Errorf("%s: exit code %d, %s", bad, code, stderr)
		}
	}
}
