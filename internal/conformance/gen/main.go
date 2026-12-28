// Command gen records what Quint does in the cases of the conformance suite.
//
//	go run ./internal/conformance/gen -quint path/to/quint [-only operators|syntax|types|effects|models|verify|temporal|runs|tests|random|upstream|traces|examples]
//
// It needs Quint, Node.js and what Quint downloads. The tests need none of them.
package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"log"
	"maps"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"

	"github.com/ymmt2005/goint/internal/conformance"
)

var backends = []string{"typescript", "rust"}

func main() {
	log.SetFlags(0)
	quint := flag.String("quint", "quint", "the quint program")
	dir := flag.String("dir", "internal/conformance", "the directory of the suite")
	builtin := flag.String("builtin", "", "the file builtin.qnt of the quint package, to record which operators there are")
	examples := flag.String("examples", "examples/oauth", "a directory with examples")
	only := flag.String("only", "", "record only this part: operators, syntax, types, effects, models, verify, temporal, runs, tests, random, upstream, traces or examples")
	kind := flag.String("kind", "", "with -only random, record only this kind of specs")
	first := flag.Int("first", 0, "with -only random, the number of the first batch. With another one than 0, the tests compare goint on specs that are new to it")
	flag.Parse()
	var stop func()
	interrupted, stop = signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	if err := errors.Join(record(*quint, *dir, *examples, *only, *kind, *first), builtins(*builtin, *dir)); err != nil {
		log.Fatal(err)
	}
}

func record(quint, dir, exampleDir, only, kind string, first int) error {
	quint, err := exec.LookPath(quint)
	if err != nil {
		return err
	}
	// Quint runs in another directory.
	if quint, err = filepath.Abs(quint); err != nil {
		return err
	}
	if dir, err = filepath.Abs(dir); err != nil {
		return err
	}
	if exampleDir, err = filepath.Abs(exampleDir); err != nil {
		return err
	}
	if work, err = os.MkdirTemp("", "conformance"); err != nil {
		return err
	}
	defer os.RemoveAll(work)
	switch only {
	case "operators":
		return operators(quint, dir)
	case "syntax":
		return syntaxTrees(quint, dir)
	case "types":
		return typeCases(quint, dir, exampleDir)
	case "effects":
		return effectCases(quint, dir)
	case "models":
		return models(quint, dir)
	case "verify":
		return verifyCalls(quint, dir)
	case "temporal":
		return temporalCalls(quint, dir)
	case "runs":
		return runCalls(quint, dir)
	case "tests":
		return runTests(quint, dir)
	case "random":
		return randomSpecs(quint, dir, kind, first)
	case "upstream":
		return errors.Join(upstreamTests(quint, dir), exampleRuns(quint, dir))
	case "traces":
		return traces(quint, dir)
	case "examples":
		return examples(quint, exampleDir)
	case "":
	default:
		return fmt.Errorf("there is no part %q", only)
	}
	return errors.Join(
		syntaxTrees(quint, dir),
		typeCases(quint, dir, exampleDir),
		effectCases(quint, dir),
		both(func() error { return operators(quint, dir) }, func() error { return models(quint, dir) }),
		verifyCalls(quint, dir),
		temporalCalls(quint, dir),
		runCalls(quint, dir),
		runTests(quint, dir),
		upstreamTests(quint, dir),
		exampleRuns(quint, dir),
		traces(quint, dir),
		randomSpecs(quint, dir, "", 0),
		examples(quint, exampleDir),
	)
}

// builtins records the names of the operators that Quint has.
func builtins(file, dir string) error {
	if file == "" {
		return nil
	}
	b, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	var names []string
	for _, m := range regexp.MustCompile(`(?m)^  (?:pure |action |temporal |run )?(?:def|val|action|temporal|run) (\w+(?:::\w+)*)`).FindAllSubmatch(b, -1) {
		names = append(names, string(m[1]))
	}
	slices.Sort(names)
	return write(filepath.Join(dir, "testdata", "builtins.json"), slices.Compact(names))
}

// interrupted ends on Ctrl-C, which does not reach Quint in its own process group.
var interrupted = context.Background()

// work is a temporary directory. Quint runs in it, since it leaves files behind.
var work string

// both runs two functions at the same time.
func both(f, g func() error) error {
	c := make(chan error)
	go func() { c <- f() }()
	err := g()
	return errors.Join(<-c, err)
}

func operators(quint, dir string) error {
	b, err := os.ReadFile(filepath.Join(dir, "operators.qnt"))
	if err != nil {
		return err
	}
	var names []string
	for _, m := range regexp.MustCompile(`(?m)^  def (c_\w+)`).FindAllSubmatch(b, -1) {
		names = append(names, string(m[1]))
	}

	// Quint drops definitions that nothing uses, so the initial action uses all of them.
	uses := make([]string, len(names))
	for i, n := range names {
		uses[i] = n + " == " + n
	}
	source := strings.Replace(string(b), "  // CASES\n", "  action init = all { n' = 0, "+strings.Join(uses, ", ")+" }\n", 1)
	spec := filepath.Join(work, "operators.qnt")
	if err := os.WriteFile(spec, []byte(source), 0o600); err != nil {
		return err
	}

	version, err := output(quint, "", "--version")
	if err != nil {
		return err
	}
	suite := conformance.Suite{Quint: strings.TrimSpace(version), Cases: map[string]map[string]conformance.Result{}}
	for _, backend := range backends {
		answers, err := repl(quint, spec, "operators", backend, names)
		if err != nil {
			return fmt.Errorf("%s: %w", backend, err)
		}
		for name, a := range answers {
			if suite.Cases[name] == nil {
				suite.Cases[name] = map[string]conformance.Result{}
			}
			suite.Cases[name][backend] = a
		}
	}
	for _, name := range slices.Sorted(maps.Keys(suite.Cases)) {
		if c := suite.Cases[name]; c["typescript"] != c["rust"] {
			fmt.Printf("the backends differ in %s: %+v\n", name, c)
		}
	}

	if err := tlcResults(quint, spec, string(b), suite.Cases); err != nil {
		return err
	}
	return write(filepath.Join(dir, "testdata", "operators.want.json"), suite)
}

// limit is how long a run of Quint can take. The slowest one that ends takes 45 seconds on a fast computer.
var limit = 5 * time.Minute

func output(quint, stdin string, args ...string) (string, error) {
	ctx, cancel := context.WithTimeout(interrupted, limit)
	defer cancel()
	cmd := exec.CommandContext(ctx, quint, args...)
	cmd.Dir = work
	// Quint starts servers. They must not live on, however Quint ends: the next run would
	// talk to them.
	ownGroup(cmd)
	defer endGroup(cmd)
	cmd.WaitDelay = 5 * time.Second
	cmd.Env = append(os.Environ(), "NO_COLOR=1")
	cmd.Stdin = strings.NewReader(stdin)
	// Quint before 0.35.1 loses the end of a long output to a pipe, but not to a file. And
	// a server that has a pipe would keep this waiting.
	stdout, err := os.CreateTemp(work, "output")
	if err != nil {
		return "", err
	}
	defer stdout.Close()
	stderr, err := os.CreateTemp(work, "errors")
	if err != nil {
		return "", err
	}
	defer stderr.Close()
	cmd.Stdout, cmd.Stderr = stdout, stderr
	runErr := cmd.Run()
	if runErr != nil && errors.Is(ctx.Err(), context.DeadlineExceeded) {
		runErr = fmt.Errorf("it did not end in %v: %w", limit, ctx.Err())
	}
	out, err := os.ReadFile(stdout.Name())
	if err != nil {
		return "", err
	}
	if runErr != nil {
		errOut, _ := os.ReadFile(stderr.Name())
		return "", fmt.Errorf("quint %s: %w\n%s%s", args[0], runErr, out, errOut)
	}
	return string(out), nil
}

var code = regexp.MustCompile(`^runtime error:\s+Error \[(QNT\d+)\]`)

// crash is the result if Quint ends without an answer.
const crash = "crash"

// repl asks the REPL of Quint for the value of each name. A case can end the REPL, so it
// starts another one for the cases after that.
func repl(quint, spec, module, backend string, names []string) (map[string]conformance.Result, error) {
	answers := map[string]conformance.Result{}
	for len(names) > 0 {
		some, err := session(quint, spec, module, backend, names)
		if err != nil {
			return nil, err
		}
		maps.Copy(answers, some)
		if names = names[len(some):]; len(names) > 0 {
			answers[names[0]] = conformance.Result{Error: crash}
			names = names[1:]
		}
	}
	return answers, nil
}

// session returns the answers up to the first case that ends the REPL.
func session(quint, spec, module, backend string, names []string) (map[string]conformance.Result, error) {
	var in strings.Builder
	if module == "main" {
		// A random spec has variables.
		in.WriteString("init\n")
	}
	for _, n := range names {
		// The marks tell which answer belongs to which name.
		fmt.Fprintf(&in, "\"<%s>\"\n%s\n", n, n)
	}
	in.WriteString("\"<end>\"\n.exit\n")
	out, err := output(quint, in.String(), "repl", "--quiet", "--backend="+backend, "--require="+spec+"::"+module)
	if err != nil {
		return nil, err
	}
	answers := map[string]conformance.Result{}
	for i, n := range names {
		next := "end"
		if i+1 < len(names) {
			next = names[i+1]
		}
		_, rest, ok := strings.Cut(out, "\"<"+n+">\"")
		answer, _, ok2 := strings.Cut(rest, "\"<"+next+">\"")
		if !ok {
			return nil, fmt.Errorf("the REPL does not get to %s:\n%s", n, out)
		}
		if !ok2 {
			return answers, nil
		}
		answer = strings.TrimSpace(answer)
		if m := code.FindStringSubmatch(answer); m != nil {
			answers[n] = conformance.Result{Error: m[1]}
			continue
		}
		v, err := parse(answer)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", n, err)
		}
		answers[n] = conformance.Result{Value: v.String()}
	}
	return answers, nil
}
