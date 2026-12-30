//go:build unix

package main

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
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
	ms := func(answer string, n int) result {
		return result{answer, time.Duration(n) * time.Millisecond, 10 << 10}
	}
	mib := func(n int) result { return result{"ok", time.Second, n << 10} }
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
		{"lost for another reason", ms("ok", 1900), ms("no answer", 10), "1 answers lost", true},
		{"won at the limit", ms("time limit", 2000), ms("ok", 1900), "0 answers won", false},
		{"won", ms("no answer", 10), ms("ok", 10), "1 answers won", false},
		{"larger", mib(100), mib(300), "1 more than twice the memory", true},
		{"average of the memory", mib(100), mib(200), "1.00 times as long and 2.00 times the memory", false},
		{"noise of the memory", mib(10), mib(50), "0 more than twice the memory", false},
		{"smaller", mib(300), mib(100), "1 less than half the memory", false},
		{"other", ms("ok", 10), ms("violation", 10), "1 other answers", true},
		{"lost at the limit, but it was fast", ms("ok", 1000), ms("time limit", 2000), "1 answers lost", true},
		{"slower without an answer", ms("no answer", 400), ms("no answer", 1000), "1 more than twice as slow", true},
		{"slower until the limit", ms("no answer", 400), ms("time limit", 2000), "1 more than twice as slow", true},
		{"faster without an answer", ms("time limit", 2000), ms("no answer", 100), "1 more than twice as fast", false},
		{"hindered without an answer", ms("no answer", 10), ms("time limit", 500), "0 more than twice as slow", true},
		{"too busy", ms("no answer", 10), ms("time limit", 500), "1 not compared", true},
		{"too busy for an answer", ms("ok", 1000), ms("time limit", 500), "0 answers lost", true},
		{"too busy before", ms("time limit", 500), ms("ok", 1000), "0 answers won", true},
		{"larger without an answer", result{"no answer", 0, 100 << 10}, result{"no answer", 0, 300 << 10}, "1 more than twice the memory", true},
		{"larger until the limit", result{"no answer", 1900 * time.Millisecond, 100 << 10}, result{"time limit", 2 * time.Second, 300 << 10}, "0 more than twice the memory", false},
	} {
		var b strings.Builder
		err := balance(&b, []property{{"a.qnt", "a", "p"}}, []result{c.before}, []result{c.now})
		if (err != nil) != c.worse || !strings.Contains(b.String(), c.in) {
			t.Errorf("%s: %v\n%s", c.name, err, &b)
		}
	}
}

// fake is the name of the variable that makes the program of this test behave like goint.
const fake = "FAKE_GOINT"

func TestMain(m *testing.M) {
	if os.Getenv(fake) == "" {
		os.Exit(m.Run())
	}
	// The property says what to do: how many MiB to use, how many MiB to print, and the answer.
	what := strings.Split(os.Args[slices.Index(os.Args, "--temporal")+1], "-")
	memory, _ := strconv.Atoi(what[0])
	text, _ := strconv.Atoi(what[1])
	used := bytes.Repeat([]byte{1}, memory<<20)
	fmt.Println("["+what[2]+"] or not:", used[0:1])
	for range text << 10 {
		fmt.Print(strings.Repeat("x", 1023) + "\n")
	}
	os.Exit(0)
}

// TestCheck checks that the memory of goint counts, but not what it prints. The output of one run must not be in the memory of the next one.
func TestCheck(t *testing.T) {
	goint, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv(fake, "1")
	// With the race detector, a program waits a second at its end, and needs some times the memory.
	t.Setenv("GORACE", "atexit_sleep_ms=0")
	run := func(what, answer string) int {
		// The time does not matter here, and the computer can be busy.
		r := check(t.Context(), time.Minute, t.TempDir(), goint, property{"a.qnt", "a", what})
		if r.answer != answer || r.time <= 0 {
			t.Errorf("%s: %v, want %s", what, r, answer)
		}
		return r.memory >> 10
	}
	small := run("1-0-ok", "ok")
	run("1-60-violation", "violation")
	if after := run("1-0-unknown", "no answer"); small < 1 || after > small+30 {
		t.Errorf("%d MiB, and %d MiB after another run has printed 60 MiB", small, after)
	}
	if large := run("150-0-ok", "ok"); large < 150 || large > 8*150 {
		t.Errorf("%d MiB, want at least 150", large)
	}
}

// TestAgainst compares two scripts, which know the properties by their names.
func TestAgainst(t *testing.T) {
	dir := t.TempDir()
	// late and busy do what a busy computer does, but only once: there is no answer in time, or it takes far more time.
	const (
		once = "if ! [ -e $0.$6 ]; then touch $0.$6; "
		late = once + "exec sleep 60; fi\n"
		busy = once + "i=0; while [ $i -lt 300000 ]; do i=$((i+1)); done; fi\n"
	)
	version := func(name, answers string) string {
		path := filepath.Join(dir, name)
		text := "#!/bin/sh\nif [ $1 = --version ]; then echo goint 1; exit; fi\n" +
			// Without the right arguments, there is no answer.
			"[ \"$GOMAXPROCS $*\" = \"1 verify " + dir + "/a.qnt --main m --temporal $6 --max-memory 1\" ] || exit 1\n" +
			// Only a copy of the other version is as new as goint.
			"[ $0 != " + dir + "/other ] || exit 1\n" +
			"case $6 in\n" + answers + "esac\n"
		if err := os.WriteFile(path, []byte(text), 0o700); err != nil {
			t.Fatal(err)
		}
		return path
	}
	const ok = "echo '[ok]';;\n"
	other := version("other", "same|lost|busy|stuck) "+ok+"hindered) "+ok+"hidden) "+late+ok)
	goint := version("goint", "same|won) "+ok+"hindered|late) "+late+ok+"busy) "+busy+ok+"stuck) exec sleep 60;;\n")
	for _, c := range []struct {
		names string
		in    []string
		worse bool
	}{
		{"same", []string{"1 properties. Both versions have an answer for 1", "0 answers lost", "0 answers won"}, false},
		{"won", []string{"0 answers lost", "1 answers won\n  a.qnt m won: ok"}, false},
		{"lost", []string{"1 answers lost\n  a.qnt m lost: no answer", "0 answers won"}, true},
		{"hindered", []string{"an answer for 1", "0 answers lost"}, false},
		{"hidden", []string{"1 answers lost"}, true},
		{"late", []string{"1 answers won"}, false},
		{"stuck", []string{"1 not compared", "0 answers lost"}, true},
		{"busy", []string{"an answer for 1", "0 more than twice as slow"}, false},
	} {
		start := time.Now()
		var b strings.Builder
		err := against(t.Context(), &b, dir, goint, other, "-- a.qnt --\nmodule m {\n  temporal "+c.names+" = true\n}\n")
		if (err != nil) != c.worse {
			t.Errorf("%s: %v", c.names, err)
		}
		for _, in := range c.in {
			if !strings.Contains(b.String(), in) {
				t.Errorf("%s: want %q in:\n%s", c.names, in, &b)
			}
		}
		if took := time.Since(start); took > 30*time.Second {
			t.Errorf("%s: %v", c.names, took)
		}
	}
}

// TestAnswerFinder checks that the answer is found, however the output comes in, and only at the start of a line.
func TestAnswerFinder(t *testing.T) {
	for text, want := range map[string]string{
		"warning\n[ok] No violation\n": "ok",
		"[violation] a: false":         "violation",
		"it says [ok]\n [violation]\n": "",
		"[okay]\n[violations\n":        "",
	} {
		for size := 1; size <= len(text); size++ {
			a := answerFinder{end: []byte("\n")}
			for part := range slices.Chunk([]byte(text), size) {
				if n, err := a.Write(part); n != len(part) || err != nil {
					t.Fatal(n, err)
				}
			}
			if a.is != want {
				t.Errorf("%q in parts of %d bytes: %q, want %q", text, size, a.is, want)
			}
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
		if err := against(t.Context(), &b, dir, "goint", c.other, suite); err == nil || !strings.Contains(err.Error(), c.want) || b.Len() > 0 {
			t.Errorf("%s: %v, want: %s\n%s", c.other, err, c.want, &b)
		}
	}
}
