//go:build unix

// Command benchmark compares goint with quint verify --backend=tlc.
//
//	go run ./benchmark [-quint path/to/quint] [-runs 3]
//	go run ./benchmark -examples [-quint path/to/quint]
//	go run ./benchmark -against path/to/another/goint
//
// The first call measures models of growing size, and the second one runs the examples of Quint. The third one compares two versions of goint, with a suite of temporal properties. It needs no Quint.
//
// It runs on Linux and macOS, and needs Quint, Java, and the Apalache that Quint downloads at its first quint verify. The time, the
// CPU time and the memory are those of all processes that a command starts. It fails if the two do not find the known number
// of states, or two different ones for an example.
package main

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"log"
	"net"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"time"
)

// model is a module in which every invariant holds, so that both sides have to visit all states.
type model struct {
	file, module string
	states       int
}

// The numbers of two-phase commit are those of the TLA+ specification.
var models = []model{
	{"examples/oauth/code_flow.qnt", "code_flow_design", 5208},
	{"benchmark/two_phase.qnt", "two_phase_6", 50816},
	{"benchmark/two_phase.qnt", "two_phase_7", 296448},
	{"benchmark/two_phase.qnt", "two_phase_8", 1745408},
}

// smallHeap is the most that each of the two Java programs may use for its objects in the second measurement of Quint.
const smallHeap = "-Xmx512m"

func main() {
	log.SetFlags(0)
	quint := flag.String("quint", "quint", "the quint program")
	runs := flag.Int("runs", 3, "how often to run each command. The table has the medians")
	examples := flag.Bool("examples", false, "run the examples of Quint, each of them once")
	other := flag.String("against", "", "another goint program to compare with")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	if *other != "" {
		err := build(ctx, func(dir, goint string) error { return against(ctx, os.Stdout, dir, goint, *other, suite) })
		if err != nil {
			stop()
			log.Fatal(err)
		}
		return
	}
	if err := compare(ctx, os.Stdout, *quint, func(ctx context.Context, w io.Writer, dir, goint, quint string) error {
		if *examples {
			return compareExamples(ctx, w, run, dir, goint, quint)
		}
		return compareModels(ctx, w, dir, goint, quint, max(*runs, 1))
	}); err != nil {
		stop()
		log.Fatal(err)
	}
}

// build builds goint, and calls do with it and a directory for files.
func build(ctx context.Context, do func(dir, goint string) error) error {
	dir, err := os.MkdirTemp("", "benchmark")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	goint := filepath.Join(dir, "goint")
	if out, err := exec.CommandContext(ctx, "go", "build", "-o", goint, "./cmd/goint").CombinedOutput(); err != nil {
		return fmt.Errorf("%w\n%s\nRun this in the root directory of the repository", err, out)
	}
	return do(dir, goint)
}

// find returns the absolute path of a program, and what it says about its version.
func find(ctx context.Context, name string) (path, version string, err error) {
	if path, err = exec.LookPath(name); err != nil {
		return "", "", err
	}
	if path, err = filepath.Abs(path); err != nil {
		return "", "", err
	}
	out, err := exec.CommandContext(ctx, path, "--version").Output()
	if err != nil {
		return "", "", fmt.Errorf("%s --version: %w", path, err)
	}
	return path, string(bytes.TrimSpace(out)), nil
}

// compare builds goint and looks for Quint before it calls do with both and a directory for files.
func compare(ctx context.Context, w io.Writer, quint string, do func(ctx context.Context, w io.Writer, dir, goint, quint string) error) error {
	quint, version, err := find(ctx, quint)
	if err != nil {
		return err
	}
	fmt.Fprintf(w, "Quint %s, %s/%s, %d CPUs\n\n", version, runtime.GOOS, runtime.GOARCH, runtime.NumCPU())
	return build(ctx, func(dir, goint string) error { return do(ctx, w, dir, goint, quint) })
}

func compareModels(ctx context.Context, w io.Writer, dir, goint, quint string, runs int) error {
	config := filepath.Join(dir, "tlc.json")
	err := os.WriteFile(config, fmt.Appendf(nil, `{"maxHeap": %q}`, smallHeap), 0o644)
	if err != nil {
		return err
	}
	fmt.Fprintf(w, "Median of %d runs\n\n", runs)
	fmt.Fprint(w, "| Model | States | | Time | CPU time | Memory |\n|---|--:|---|--:|--:|--:|\n")
	for _, m := range models {
		if m.file, err = filepath.Abs(m.file); err != nil {
			return err
		}
		tlc := []string{quint, "verify", m.file, "--main=" + m.module, "--backend=tlc", "--verbosity=3"}
		for _, c := range []struct {
			name  string
			found *regexp.Regexp
			env   []string
			args  []string
		}{
			{"goint", gointStates, nil, []string{goint, "verify", m.file, "--main=" + m.module}},
			{"Quint with TLC", tlcStates, nil, tlc},
			{"the same with a small heap", tlcStates, []string{"JVM_ARGS=" + smallHeap}, append(slices.Clip(tlc), "--tlc-config="+config)},
		} {
			var all []usage
			for range runs {
				u, err := measure(ctx, dir, m, c.found, c.env, c.args)
				if err != nil {
					return fmt.Errorf("%s, %s: %w", m.module, c.name, err)
				}
				all = append(all, u)
			}
			fmt.Fprintf(w, "| `%s` | %d | %s | %s | %s | %s |\n", m.module, m.states, c.name,
				seconds(median(all, func(u usage) time.Duration { return u.wall })),
				seconds(median(all, func(u usage) time.Duration { return u.cpu })),
				megabytes(median(all, func(u usage) int { return u.memory })))
		}
	}
	return nil
}

func median[T cmp.Ordered](all []usage, of func(usage) T) T {
	var values []T
	for _, u := range all {
		values = append(values, of(u))
	}
	slices.Sort(values)
	return values[len(values)/2]
}

func seconds(d time.Duration) string {
	switch {
	case d < 100*time.Millisecond:
		return fmt.Sprintf("%.2f s", d.Seconds())
	case d < 10*time.Second:
		return fmt.Sprintf("%.1f s", d.Seconds())
	}
	return fmt.Sprintf("%.0f s", d.Seconds())
}

func megabytes(kib int) string { return fmt.Sprintf("%d MB", kib*1024/1_000_000) }

var (
	gointStates = regexp.MustCompile(`No violation found \((\d+) states?`)
	tlcStates   = regexp.MustCompile(`(\d+) distinct states found, 0 states left`)
)

// usage is what a command and all its children took. The memory is the largest sum at one time, in KiB.
type usage struct {
	wall, cpu time.Duration
	memory    int
}

// measure runs a command, which has to find all states of a model.
func measure(ctx context.Context, dir string, m model, found *regexp.Regexp, env, args []string) (usage, error) {
	u, text, err := run(ctx, dir, found == tlcStates, env, args)
	if err != nil {
		return usage{}, fmt.Errorf("%w\n%s", err, text)
	}
	n, err := count(found, text)
	if err == nil && n != m.states {
		err = fmt.Errorf("found %d states, want %d", n, m.states)
	}
	return u, err
}

// count finds the number of states in the output of a command.
func count(found *regexp.Regexp, text []byte) (int, error) {
	match := found.FindSubmatch(text)
	if match == nil {
		return 0, fmt.Errorf("no number of states in the output:\n%s", text)
	}
	return strconv.Atoi(string(match[1]))
}

// run runs a command in a directory, and returns its output, also with an error.
func run(ctx context.Context, dir string, quint bool, env, args []string) (u usage, text []byte, err error) {
	out, err := os.Create(filepath.Join(dir, "output"))
	if err != nil {
		return usage{}, nil, err
	}
	defer out.Close()
	// Quint and TLC leave files there, some gigabytes if TLC has to stop.
	tmp := filepath.Join(dir, "tmp")
	if err := os.Mkdir(tmp, 0o755); err != nil {
		return usage{}, nil, err
	}
	defer os.RemoveAll(tmp)
	if quint {
		// Without a port of its own, Quint could talk to a server that somebody else started, which would not count. That the port was
		// just in use matters on WSL: others do not refuse a connection there, and Quint would wait 5 seconds for an answer.
		port, err := freePort()
		if err != nil {
			return usage{}, nil, err
		}
		args = append(slices.Clip(args), fmt.Sprintf("--server-endpoint=localhost:%d", port))
	}
	cmd := exec.CommandContext(ctx, args[0], args[1:]...)
	cmd.Dir = dir // Quint leaves files there.
	cmd.Stdout, cmd.Stderr = out, out
	cmd.Env = append(append(os.Environ(), "TMPDIR="+tmp), env...)
	// All children are in the group of the command.
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
	start := time.Now()
	if err := cmd.Start(); err != nil {
		return usage{}, nil, err
	}
	defer func() { _ = syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }()
	ended := make(chan struct{})
	var watchErr error
	watched := make(chan struct{})
	go func() {
		defer close(watched)
		u, watchErr = watch(cmd.Process.Pid, ended)
	}()
	runErr := cmd.Wait()
	wall := time.Since(start)
	close(ended)
	<-watched
	u.wall = wall
	// The system knows this for the command itself, which can be over before the first look at it.
	u.memory = max(u.memory, peak(cmd.ProcessState))
	u.cpu = max(u.cpu, cmd.ProcessState.UserTime()+cmd.ProcessState.SystemTime())
	text, err = os.ReadFile(out.Name())
	return u, text, errors.Join(runErr, watchErr, err)
}

func freePort() (int, error) {
	l, err := net.Listen("tcp", "localhost:0")
	if err != nil {
		return 0, err
	}
	defer l.Close()
	return l.Addr().(*net.TCPAddr).Port, nil
}

// errWatch means that a usage is not known, however the command ended.
var errWatch = errors.New("ps does not list the processes")

// watch looks at the processes of a group until ended is closed.
func watch(group int, ended <-chan struct{}) (usage, error) {
	w := watcher{group: group, times: map[int]time.Duration{}}
	for {
		// The output of ps is the same on Linux and macOS, except for the fractions of a second, which Linux does not show.
		out, err := exec.Command("ps", "-A", "-o", "pgid=,pid=,rss=,time=").Output()
		if err != nil {
			return usage{}, fmt.Errorf("%w: %v", errWatch, err) // The exit code of ps says nothing about the command.
		}
		w.look(string(out))
		select {
		case <-ended:
			return w.usage(), nil
		case <-time.After(50 * time.Millisecond):
		}
	}
}

// watcher adds up what ps says about a group.
type watcher struct {
	group, memory int
	// times has the last known time of each process, also of those that have ended.
	times map[int]time.Duration
}

func (w *watcher) look(ps string) {
	sum := 0
	for line := range strings.Lines(ps) {
		if p, ok := parseProcess(line); ok && p.group == w.group {
			sum += p.memory
			w.times[p.id] = p.cpu
		}
	}
	w.memory = max(w.memory, sum)
}

func (w *watcher) usage() usage {
	u := usage{memory: w.memory}
	for _, t := range w.times {
		u.cpu += t
	}
	return u
}

// process is a line of ps.
type process struct {
	group, id, memory int
	cpu               time.Duration
}

func parseProcess(line string) (process, bool) {
	f := strings.Fields(line)
	if len(f) != 4 {
		return process{}, false
	}
	group, err1 := strconv.Atoi(f[0])
	id, err2 := strconv.Atoi(f[1])
	memory, err3 := strconv.Atoi(f[2])
	cpu, err4 := parseTime(f[3])
	return process{group, id, memory, cpu}, errors.Join(err1, err2, err3, err4) == nil
}

// parseTime reads a time such as 02:03:04 or 2:03.45. It refuses one with days, as other programs can have.
func parseTime(s string) (time.Duration, error) {
	total := 0.0
	for part := range strings.SplitSeq(s, ":") {
		n, err := strconv.ParseFloat(part, 64)
		if err != nil {
			return 0, err
		}
		total = total*60 + n
	}
	return time.Duration(total * float64(time.Second)), nil
}

// peak returns the largest memory of a process that has ended, in KiB. On Linux, this is at least the memory of this program until now, since a new process starts with that of its parent.
func peak(state *os.ProcessState) int {
	size := int(state.SysUsage().(*syscall.Rusage).Maxrss)
	if runtime.GOOS == "darwin" {
		size /= 1024
	}
	return size
}
