package main

import (
	"fmt"
	"strings"
	"testing"
)

// TestCheckSharesMemory checks that models that fit into the memory only one by one do not stop each other.
func TestCheckSharesMemory(t *testing.T) {
	const models = 6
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
