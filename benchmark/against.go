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
}

func (r result) known() bool { return r.answer == "ok" || r.answer == "violation" }

func (r result) String() string { return fmt.Sprintf("%s %.2f s", r.answer, r.time.Seconds()) }

// against compares goint with another version of it, with each property of the suite. It returns an error if this version is worse in a way that nothing else can make up for: an answer is lost, or a property takes much longer.
func against(ctx context.Context, w io.Writer, dir, goint, other string) error {
	other, version, err := find(ctx, other)
	if err != nil {
		return err
	}
	// Any other program would have no answers, and all of this version would count as won.
	if !strings.HasPrefix(version, "goint ") {
		return fmt.Errorf("%s is not goint: its version is %q", other, version)
	}
	files := split(suite)
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			return err
		}
	}
	all := properties(files)
	before, now := make([]result, len(all)), make([]result, len(all))
	var wg sync.WaitGroup
	next := make(chan int)
	for range max(1, runtime.NumCPU()*3/4) {
		wg.Go(func() {
			for i := range next {
				// Both run at almost the same time, so another load of the computer changes both.
				before[i], now[i] = check(ctx, dir, other, all[i]), check(ctx, dir, goint, all[i])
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

// check asks a version of goint about a property. The time is that of the CPU.
func check(ctx context.Context, dir, goint string, p property) result {
	ctx, cancel := context.WithTimeout(ctx, suiteLimit)
	defer cancel()
	cmd := exec.CommandContext(ctx, goint, "verify", filepath.Join(dir, p.file), "--main", p.module, "--temporal", p.name, "--max-memory", "1")
	cmd.Env = append(os.Environ(), "GOMAXPROCS=1")
	out, err := cmd.CombinedOutput()
	r := result{answer: "no answer"}
	if cmd.ProcessState != nil {
		r.time = cmd.ProcessState.UserTime() + cmd.ProcessState.SystemTime()
	}
	var exit *exec.ExitError
	switch {
	case ctx.Err() != nil:
		r.answer = "time limit"
	case err != nil && !errors.As(err, &exit):
		r.answer = err.Error()
	default:
		for _, answer := range []string{"ok", "violation"} {
			if strings.HasPrefix(string(out), "["+answer+"]") || strings.Contains(string(out), "\n["+answer+"]") {
				r.answer = answer
			}
		}
	}
	return r
}

// noise is a difference between two times that says nothing.
const noise = 50 * time.Millisecond

// balance shows what is better and what is worse now.
func balance(w io.Writer, all []property, before, now []result) error {
	var known, lost, won, slower, faster, other []string
	var was, is time.Duration
	factor := 0.0
	for i, p := range all {
		b, n := before[i], now[i]
		line := fmt.Sprintf("  %s: %v, before %v", p, n, b)
		switch {
		case b.known() && n.known() && b.answer != n.answer:
			other = append(other, line)
		case b.known() && n.known():
			known = append(known, line)
			was, is = was+b.time, is+n.time
			factor += math.Log((n.time + noise).Seconds() / (b.time + noise).Seconds())
			if n.time > 2*b.time+noise {
				slower = append(slower, line)
			} else if b.time > 2*n.time+noise {
				faster = append(faster, line)
			}
		// Near the limit, it is chance which of the two ends in time.
		case b.known() && b.time < suiteLimit*3/4:
			lost = append(lost, line)
		case n.known() && n.time < suiteLimit*3/4:
			won = append(won, line)
		}
	}
	fmt.Fprintf(w, "%d properties. Both versions have an answer for %d: %.1f s, before %.1f s, and on average %.2f times as long\n",
		len(all), len(known), is.Seconds(), was.Seconds(), math.Exp(factor/float64(max(len(known), 1))))
	for _, part := range []struct {
		name  string
		lines []string
	}{{"other answers", other}, {"answers lost", lost}, {"answers won", won}, {"more than twice as slow", slower}, {"more than twice as fast", faster}} {
		fmt.Fprintf(w, "\n%d %s\n", len(part.lines), part.name)
		for _, line := range part.lines {
			fmt.Fprintln(w, line)
		}
	}
	if len(other)+len(lost)+len(slower) > 0 {
		return errors.New("this version is worse for some of them. Something else that is faster does not make up for it")
	}
	return nil
}
