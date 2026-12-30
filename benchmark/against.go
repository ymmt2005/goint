//go:build unix

package main

import (
	"cmp"
	"context"
	_ "embed"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"
)

// suite has specs with temporal properties, each after a line with its name. Most of them are from reviews of the search, which found one that was slow or had no answer. combos.qnt has many combinations of assumptions and goals.
//
//go:embed suite.txt
var suite string

// suiteLimit is how long goint can take for a property of the suite.
const suiteLimit = 2 * time.Second

// property is one of a module of the suite.
type property struct{ file, module, name string }

func (p property) String() string { return p.file + " " + p.module + " " + p.name }

// result is an answer of goint, or why there is none.
type result struct {
	answer string
	time   time.Duration
	// memory is the largest one, in KiB.
	memory int
}

func (r result) known() bool { return r.answer == "ok" || r.answer == "violation" }

// timeLimit is the answer if there is none in time.
const timeLimit = "time limit"

// near says that a time is so near to the limit that it is chance whether there is an answer.
func (r result) near() bool { return r.time > suiteLimit*3/4 }

// hindered says that other processes took so much of the CPU that this one had not enough of it in time.
func (r result) hindered() bool { return r.answer == timeLimit && !r.near() }

func (r result) String() string {
	return fmt.Sprintf("%s %.2f s %d MiB", r.answer, r.time.Seconds(), r.memory>>10)
}

// against compares goint with another version of it, with each property of a suite. It returns an error if this version is worse in a way that nothing else can make up for: an answer is lost, or a property takes much more time or memory.
func against(ctx context.Context, w io.Writer, dir, goint, other, specs string) error {
	other, version, err := find(ctx, other)
	if err != nil {
		return err
	}
	// Any other program would have no answers, and all of this version would count as won.
	if !strings.HasPrefix(version, "goint ") {
		return fmt.Errorf("%s is not goint: its version is %q", other, version)
	}
	// goint has just been built, and a new file counts for more memory than an old one with the same content. So this must be a new file, too.
	program, err := os.ReadFile(other)
	if err != nil {
		return err
	}
	other = filepath.Join(dir, "before")
	if err := os.WriteFile(other, program, 0o700); err != nil {
		return err
	}
	files := split(specs)
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			return err
		}
	}
	all := properties(files)
	before, now := make([]result, len(all)), make([]result, len(all))
	// Both run at almost the same time, so another load of the computer changes both.
	compare := func(i int) {
		before[i], now[i] = check(ctx, suiteLimit, dir, other, all[i]), check(ctx, suiteLimit, dir, goint, all[i])
	}
	var wg sync.WaitGroup
	next := make(chan int)
	for range max(1, runtime.NumCPU()*3/4) {
		wg.Go(func() {
			for i := range next {
				compare(i)
			}
		})
	}
	for i := range all {
		next <- i
	}
	close(next)
	wg.Wait()
	if err := ctx.Err(); err != nil {
		return err
	}
	// The limit is about real time, and other processes also change the time and the memory a little. So whatever looks worse gets a second chance, alone.
	for i := range all {
		if changeOf(before[i], now[i]).worse() {
			compare(i)
		}
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	return balance(w, all, before, now)
}

// split returns the specs of the suite by their names.
func split(suite string) map[string]string {
	files := map[string]string{}
	for _, part := range strings.Split("\n"+suite, "\n-- ")[1:] {
		name, text, _ := strings.Cut(part, " --\n")
		files[name] = text + "\n"
	}
	return files
}

var (
	modules   = regexp.MustCompile(`(?m)^\s*module\s+(\w+)\s*\{`)
	temporals = regexp.MustCompile(`(?m)^\s*temporal (\w+)\s*(?::\s*bool\s*)?=`)
	constants = regexp.MustCompile(`(?m)^\s*const `)
	instances = regexp.MustCompile(`import (\w+)(?:\([^)]*\))?\.\*`)
)

// properties returns what there is to check: the temporal definitions without parameters, in each module that has them or imports them, if it has no constants.
func properties(files map[string]string) []property {
	var all []property
	for file, text := range files {
		names, places := modules.FindAllStringSubmatch(text, -1), modules.FindAllStringIndex(text, -1)
		in := map[string][]string{}
		for i, m := range names {
			end := len(text)
			if i+1 < len(places) {
				end = places[i+1][0]
			}
			body := text[places[i][1]:end]
			for _, t := range temporals.FindAllStringSubmatch(body, -1) {
				in[m[1]] = append(in[m[1]], t[1])
			}
			for _, from := range instances.FindAllStringSubmatch(body, -1) {
				in[m[1]] = append(in[m[1]], in[from[1]]...)
			}
			if constants.MatchString(body) {
				continue
			}
			for _, name := range in[m[1]] {
				all = append(all, property{file, m[1], name})
			}
		}
	}
	slices.SortFunc(all, func(a, b property) int { return cmp.Compare(a.String(), b.String()) })
	return slices.Compact(all)
}

// check asks a version of goint about a property, with a limit for the real time. The time of the result is that of the CPU.
func check(ctx context.Context, limit time.Duration, dir, goint string, p property) result {
	ctx, cancel := context.WithTimeout(ctx, limit)
	defer cancel()
	cmd := exec.CommandContext(ctx, goint, "verify", filepath.Join(dir, p.file), "--main", p.module, "--temporal", p.name, "--max-memory", "1")
	cmd.Env = append(os.Environ(), "GOMAXPROCS=1")
	out := answerFinder{end: []byte("\n")}
	cmd.Stdout, cmd.Stderr = &out, &out
	err := cmd.Run()
	r := result{answer: "no answer"}
	if cmd.ProcessState != nil {
		r.time = cmd.ProcessState.UserTime() + cmd.ProcessState.SystemTime()
		r.memory = peak(cmd.ProcessState)
	}
	var exit *exec.ExitError
	switch {
	case ctx.Err() != nil:
		r.answer = timeLimit
	case err != nil && !errors.As(err, &exit):
		r.answer = err.Error()
	case out.is != "":
		r.answer = out.is
	}
	return r
}

// answerFinder looks for the answer in what goint prints, and does not keep the rest. A loop can have many MB, and all that this program ever had in memory counts for each process that it starts after that.
type answerFinder struct {
	// end is the last part of the output, since an answer can come in several parts. It starts with the end of a line, so that the first line is like all others.
	end []byte
	is  string
}

var answers = regexp.MustCompile(`\n\[(ok|violation)\]`)

func (a *answerFinder) Write(text []byte) (int, error) {
	a.end = append(a.end, text...)
	if m := answers.FindSubmatch(a.end); m != nil {
		a.is = string(m[1])
	}
	if more := len(a.end) - len("\n[violation"); more > 0 {
		a.end = append(a.end[:0], a.end[more:]...)
	}
	return len(text), nil
}

// These are differences between two results that say nothing. The memory is in KiB.
const (
	noise       = 50 * time.Millisecond
	memoryNoise = 32 << 10
)

// change is what is different between two results.
type change struct {
	// hindered says that nobody knows what is different.
	hindered bool

	other, lost, won, slower, faster, larger, smaller bool
}

func (c change) worse() bool { return c.hindered || c.other || c.lost || c.slower || c.larger }

func changeOf(before, now result) change {
	if before.hindered() || now.hindered() {
		return change{hindered: true}
	}
	if before.known() != now.known() {
		chance := before.near() && now.answer == timeLimit || now.near() && before.answer == timeLimit
		return change{lost: before.known() && !chance, won: now.known() && !chance}
	}
	// It also matters what somebody waits for and needs only to hear that a property is too large.
	c := change{
		other:  before.known() && before.answer != now.answer,
		slower: now.time > 2*before.time+noise,
		faster: before.time > 2*now.time+noise,
	}
	// Without the limit for the time, there could be more.
	if before.answer != timeLimit && now.answer != timeLimit {
		c.larger = now.memory > 2*before.memory+memoryNoise
		c.smaller = before.memory > 2*now.memory+memoryNoise
	}
	return c
}

// balance shows what is better and what is worse now.
func balance(w io.Writer, all []property, before, now []result) error {
	parts := []struct {
		name  string
		is    func(change) bool
		lines []string
	}{
		{name: "not compared, since one of the two got too little of the CPU, or waited for something", is: func(c change) bool { return c.hindered }},
		{name: "other answers", is: func(c change) bool { return c.other }},
		{name: "answers lost", is: func(c change) bool { return c.lost }},
		{name: "answers won", is: func(c change) bool { return c.won }},
		{name: "more than twice as slow", is: func(c change) bool { return c.slower }},
		{name: "more than twice as fast", is: func(c change) bool { return c.faster }},
		{name: "more than twice the memory", is: func(c change) bool { return c.larger }},
		{name: "less than half the memory", is: func(c change) bool { return c.smaller }},
	}
	known, worse := 0, false
	var was, is time.Duration
	longer, larger := 0.0, 0.0
	for i, p := range all {
		b, n := before[i], now[i]
		if b.known() && n.known() {
			known++
			was, is = was+b.time, is+n.time
			longer += math.Log((n.time + noise).Seconds() / (b.time + noise).Seconds())
			larger += math.Log(float64(n.memory) / float64(b.memory))
		}
		c := changeOf(b, n)
		worse = worse || c.worse()
		for i := range parts {
			if parts[i].is(c) {
				parts[i].lines = append(parts[i].lines, fmt.Sprintf("  %s: %v, before %v", p, n, b))
			}
		}
	}
	average := func(sum float64) float64 { return math.Exp(sum / float64(max(known, 1))) }
	fmt.Fprintf(w, "%d properties. Both versions have an answer for %d: %.1f s, before %.1f s, and on average %.2f times as long and %.2f times the memory\n",
		len(all), known, is.Seconds(), was.Seconds(), average(longer), average(larger))
	for _, part := range parts {
		fmt.Fprintf(w, "\n%d %s\n", len(part.lines), part.name)
		for _, line := range part.lines {
			fmt.Fprintln(w, line)
		}
	}
	if worse {
		return errors.New("this version is worse for some of them, or not compared. Something else that is better does not make up for it")
	}
	return nil
}
