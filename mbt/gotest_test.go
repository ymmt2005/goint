package mbt

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// TestWithGo runs the test of the example with go test in a module of its own, as a user does.
func TestWithGo(t *testing.T) {
	if _, err := exec.LookPath("go"); err != nil {
		t.Skip("there is no go command")
	}
	if testing.Short() {
		t.Skip("this compiles a program several times")
	}
	repo, err := filepath.Abs("..")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	// go test keeps no result for files that are younger than 2 s, and notices a change by the size and the time.
	written := time.Now().Add(-time.Hour)
	write := func(name, text string) {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
		written = written.Add(time.Second)
		if err := os.Chtimes(path, written, written); err != nil {
			t.Fatal(err)
		}
	}
	read := func(path string) string {
		t.Helper()
		b, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(b)
	}
	const example = "../examples/login/"
	code, tests, spec := read(example+"login.go"), read(example+"login_test.go"), read(example+"login.qnt")
	// The rules are in a file of their own here, so that an import can change.
	const rules = "module login {"
	rest := strings.Index(spec, "/// Every order of the steps")
	design := strings.ReplaceAll(spec[rest:], "import login.*", `import login.* from "./rules"`)
	tests = strings.ReplaceAll(tests, `File: "login.qnt"`, `File: "testdata/login.qnt"`)

	write("go.mod", "module example.com/login\n\ngo 1.27\n\nrequire github.com/ymmt2005/goint v0.0.0\n\nreplace github.com/ymmt2005/goint => "+filepath.ToSlash(repo)+"\n")
	write("go.sum", read("../go.sum"))
	write("login.go", code)
	write("login_test.go", tests)
	write("testdata/login.qnt", design)
	write("testdata/rules.qnt", spec[strings.Index(spec, rules):rest])

	const passed, failed = "ok  \texample.com/login", "FAIL\texample.com/login"
	run := func(want string, cached bool, texts ...string) {
		t.Helper()
		cmd := exec.Command("go", "test", ".")
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "GOFLAGS=-mod=mod", "GOPROXY=off", "GOWORK=off")
		b, _ := cmd.CombinedOutput()
		out := string(b)
		if !strings.Contains(out, want) || strings.Contains(out, "(cached)") != cached {
			t.Fatalf("want %q, from the cache: %v. go test says\n%s", want, cached, out)
		}
		for _, text := range texts {
			if !strings.Contains(out, text) {
				t.Errorf("no %q in\n%s", text, out)
			}
		}
	}
	change := func(name, text, old, new string) {
		t.Helper()
		if strings.Count(text, old) != 1 {
			t.Fatalf("%q is not once in %s", old, name)
		}
		write(name, strings.Replace(text, old, new, 1))
	}
	run(passed, false)
	run(passed, true)

	// Bugs in the code. Both kinds of tests find the first one, and only a history the others.
	change("login.go", code, "c.wrong >= maxWrong", "c.wrong > maxWrong")
	run(failed, false, "--- FAIL: TestCases", "--- FAIL: TestHistories", "The spec up to there")
	// The README shows this test and this bug.
	readme := strings.ReplaceAll(read("../README.md"), "\r\n", "\n")
	block := func(start string) string {
		i := strings.Index(readme, "```"+start)
		if i < 0 {
			t.Fatalf("the README has no block with %q", start)
		}
		text, _, _ := strings.Cut(readme[i+len("```"):], "```")
		return text
	}
	if shown := strings.TrimPrefix(block("go\nfunc TestHistories"), "go\n"); !strings.Contains(read(example+"login_test.go"), shown) {
		t.Errorf("the example has no\n%s", shown)
	}
	var lines []string
	for line := range strings.Lines(strings.Trim(block("\nstate 5: the server"), "\n")) {
		lines = append(lines, strings.TrimSpace(line))
	}
	change("login.go", code, "	s.codes[person] = c\n	return err", "	return err")
	run(failed, false, append(lines, "--- FAIL: TestHistories")...)
	change("login.go", code, "s.Now().Add(validFor)", "s.codes[person].expires.Add(validFor)")
	run(failed, false, "--- FAIL: TestHistories")
	write("login.go", code)

	// Another rule in an imported file, and another step in the spec. go test must notice both.
	rulesText := read(filepath.Join(dir, "testdata/rules.qnt"))
	change("testdata/rules.qnt", rulesText, "MAX_WRONG = 3", "MAX_WRONG = 4")
	run(failed, false, "--- FAIL: TestCases", "--- FAIL: TestHistories")
	write("testdata/rules.qnt", rulesText)
	change("testdata/login.qnt", design, `does("send", NO_ENTRY)`, `does("resend", NO_ENTRY)`)
	run(failed, false, `there is no step "resend"`)
	write("testdata/login.qnt", design)

	// A test must not depend on a file that go test does not watch.
	write("login_test.go", strings.ReplaceAll(tests, `File: "testdata/login.qnt"`, `File: "`+filepath.ToSlash(filepath.Join(repo, "examples/login/login.qnt"))+`"`))
	run(failed, false, "is not in the Go module of the test")
	outside := filepath.Join(t.TempDir(), "cases.json")
	if err := os.WriteFile(outside, []byte(read(example+"testdata/quint/cases.json")), 0o600); err != nil {
		t.Fatal(err)
	}
	const fromSpec, toFile = `mbt.Spec{File: "testdata/login.qnt", Module: "login_cases"}`, "mbt.File(%q)"
	change("login_test.go", tests, fromSpec, fmt.Sprintf(toFile, filepath.ToSlash(outside)))
	run(failed, false, "is not in the Go module of the test")

	// It watches a file in the module.
	data := read(example + "testdata/quint/cases.json")
	write("testdata/cases.json", data)
	change("login_test.go", tests, fromSpec, fmt.Sprintf(toFile, "testdata/cases.json"))
	run(passed, false)
	run(passed, true)
	write("testdata/cases.json", strings.Replace(data, `"SignedIn"`, `{"Refused": "used"}`, 1))
	run(failed, false, "--- FAIL: TestCases")
	write("login_test.go", tests)
	run(passed, false)
}
