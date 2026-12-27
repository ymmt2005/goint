//go:build unix

package main

import (
	"context"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

// TestOutputEndsServers runs a fake quint that leaves a server behind.
func TestOutputEndsServers(t *testing.T) {
	oldWork, oldInterrupted, oldLimit := work, interrupted, limit
	defer func() { work, interrupted, limit = oldWork, oldInterrupted, oldLimit }()
	for _, c := range []struct {
		name, end, want string
	}{
		{"good end", "exit 0", ""},
		{"bad end", "exit 3", "exit status 3"},
		{"interrupted", "sleep 60", "killed"},
		{"too long", "sleep 60", "it did not end in 500ms"},
	} {
		t.Run(c.name, func(t *testing.T) {
			work = t.TempDir()
			quint, pidFile := filepath.Join(work, "quint"), filepath.Join(work, "pid")
			script := "#!/bin/sh\nsleep 60 &\necho $! > " + pidFile + "\necho answer\n" + c.end + "\n"
			if err := os.WriteFile(quint, []byte(script), 0o755); err != nil {
				t.Fatal(err)
			}
			ctx, cancel := context.WithCancel(t.Context())
			defer cancel()
			interrupted = ctx
			if c.name == "interrupted" {
				time.AfterFunc(500*time.Millisecond, cancel)
			}
			limit = oldLimit
			if c.name == "too long" {
				limit = 500 * time.Millisecond
			}
			start := time.Now()
			out, err := output(quint, "", "verify")
			if d := time.Since(start); d > 4*time.Second {
				t.Errorf("it took %v", d)
			}
			if c.want == "" && (err != nil || out != "answer\n") || c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)) {
				t.Errorf("got %q (%v)", out, err)
			}
			b, err := os.ReadFile(pidFile)
			if err != nil {
				t.Fatal(err)
			}
			pid, err := strconv.Atoi(strings.TrimSpace(string(b)))
			if err != nil {
				t.Fatal(err)
			}
			// Init may take a moment to collect the dead process.
			for range 100 {
				if syscall.Kill(pid, 0) != nil {
					return
				}
				time.Sleep(20 * time.Millisecond)
			}
			t.Error("the server lives on")
		})
	}
}
