package conformance

import (
	"fmt"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/exec"
)

// TestMessages checks that no optimization but two changes the messages of q::debug. TestTraces of cmd/goint compares them with those of Quint.
// The two keep the value of a definition for the whole run or for one state, as Quint does. So they are always on where somebody sees the messages.
func TestMessages(t *testing.T) {
	p := load(t, "traces.qnt")
	main, err := p.Main("traces")
	if err != nil {
		t.Fatal(err)
	}
	tests, _, err := compile.Tests(p, main, func(name string) bool { return strings.HasSuffix(name, "Test") })
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.ForTests(p, main, tests)
	if err != nil {
		t.Fatal(err)
	}
	messages := 0
	for i, name := range tests {
		want := ""
		for _, off := range offs() {
			off &^= exec.Constants | exec.States
			m, err := exec.New(program, exec.Options{Runs: true, Tests: true, Explain: true, Off: off})
			if err != nil {
				t.Fatal(err)
			}
			if !m.Debugs {
				t.Error("the model does not know that there are messages")
			}
			r := m.Runner(new(atomic.Bool))
			if _, _, _, err := r.Run(i, 1); err != nil && !strings.Contains(name, "failed") && !strings.Contains(name, "assert") {
				t.Fatal(name, err)
			}
			got := fmt.Sprint(r.Trace().Messages)
			if want == "" {
				want = got
				messages += len(r.Trace().Messages)
			}
			if got != want {
				t.Errorf("%s without %b:\ngot  %s\nwant %s", name, off, got, want)
			}
		}
	}
	if messages < 30 {
		t.Errorf("only %d messages", messages)
	}
}
