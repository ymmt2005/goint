//go:build unix

package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

func TestSuite(t *testing.T) {
	files := split(suite)
	if len(files) != strings.Count("\n"+suite, "\n-- ") {
		t.Error("two specs of the suite have the same name")
	}
	all := properties(files)
	for _, want := range []property{{"few.qnt", "r16", "three"}, {"combos.qnt", "r20b", "fairAll_goesOn_someStays__invariant"}, {"open.qnt", "open", "pick"}} {
		if !slices.Contains(all, want) {
			t.Errorf("the suite does not have %v", want)
		}
	}
	for name := range files {
		if !slices.ContainsFunc(all, func(p property) bool { return p.file == name }) {
			t.Errorf("goint would check nothing in %s", name)
		}
	}
}

func TestBalance(t *testing.T) {
	ms := func(answer string, n int) result { return result{answer, time.Duration(n) * time.Millisecond} }
	for _, c := range []struct {
		name        string
		before, now result
		in          string
		worse       bool
	}{
		{"same", ms("ok", 100), ms("ok", 120), "Both versions have an answer for 1", false},
		{"slower", ms("violation", 10), ms("violation", 200), "1 more than twice as slow", true},
		{"noise", ms("ok", 10), ms("ok", 40), "0 more than twice as slow", false},
		{"faster", ms("ok", 500), ms("ok", 100), "1 more than twice as fast", false},
		{"lost", ms("violation", 10), ms("time limit", 2000), "1 answers lost", true},
		{"lost at the limit", ms("ok", 1900), ms("time limit", 2000), "0 answers lost", false},
		{"won", ms("no answer", 10), ms("ok", 10), "1 answers won", false},
		{"other", ms("ok", 10), ms("violation", 10), "1 other answers", true},
	} {
		var b strings.Builder
		err := balance(&b, []property{{"a.qnt", "a", "p"}}, []result{c.before}, []result{c.now})
		if (err != nil) != c.worse || !strings.Contains(b.String(), c.in) {
			t.Errorf("%s: %v\n%s", c.name, err, &b)
		}
	}
}

// TestAgainstWhat checks that nothing is compared with a program that is not there or is not goint.
func TestAgainstWhat(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string, mode os.FileMode) string {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(text), mode); err != nil {
			t.Fatal(err)
		}
		return path
	}
	for _, c := range []struct{ other, want string }{
		{filepath.Join(dir, "nothing"), "no such file"},
		{write("text", "#!/bin/sh\necho goint 1\n", 0o600), "permission denied"},
		{write("fails", "#!/bin/sh\nexit 1\n", 0o700), "--version: exit status 1"},
		{write("another", "#!/bin/sh\necho another 1\n", 0o700), "is not goint"},
	} {
		var b strings.Builder
		if err := against(t.Context(), &b, dir, "goint", c.other); err == nil || !strings.Contains(err.Error(), c.want) || b.Len() > 0 {
			t.Errorf("%s: %v, want: %s\n%s", c.other, err, c.want, &b)
		}
	}
}
