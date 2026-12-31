package mbt

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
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
	code, tests, spec, histories := read(example+"login.go"), read(example+"login_test.go"), read(example+"login.qnt"), read(example+"login_histories.qnt")
	// The rules are in a file of their own here, which the tests only import, so that an import can change.
	const rules = "module login {"
	rest := strings.Index(spec, "/// Every order of the steps")
	design := strings.ReplaceAll(spec[rest:], "import login.*", `import login.* from "./rules"`)
	histories = strings.ReplaceAll(histories, `import login.* from "./login"`, `import login.* from "./rules"`)
	tests = strings.ReplaceAll(tests, `File: "login`, `File: "testdata/login`)

	write("go.mod", "module example.com/login\n\ngo 1.27\n\nrequire github.com/ymmt2005/goint v0.0.0\n\nreplace github.com/ymmt2005/goint => "+filepath.ToSlash(repo)+"\n")
	write("go.sum", read("../go.sum"))
	write("login.go", code)
	write("login_test.go", tests)
	write("testdata/login.qnt", design)
	write("testdata/login_histories.qnt", histories)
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
	change("login.go", code, "	s.codes[person] = c\n	return err", "	return err")
	run(failed, false, "--- FAIL: TestHistories")
	change("login.go", code, "s.Now().Add(validFor)", "s.codes[person].expires.Add(validFor)")
	run(failed, false, "--- FAIL: TestHistories")
	write("login.go", code)

	// Another rule in an imported file, and another step in the spec. go test must notice both.
	rulesText := read(filepath.Join(dir, "testdata/rules.qnt"))
	change("testdata/rules.qnt", rulesText, "MAX_WRONG = 3", "MAX_WRONG = 4")
	run(failed, false, "--- FAIL: TestCases", "--- FAIL: TestHistories")
	write("testdata/rules.qnt", rulesText)
	change("testdata/login_histories.qnt", histories, "  action historyStep = any {\n    all { send, answer' = NO_ENTRY },", "  action resend = all { send, answer' = NO_ENTRY }\n  action historyStep = any {\n    resend,")
	run(failed, false, "there is no step resend {}")
	write("testdata/login_histories.qnt", histories)

	// A test must not depend on a file that go test does not watch.
	change("login_test.go", tests, `"testdata/login.qnt"`, `"`+filepath.ToSlash(filepath.Join(repo, "examples/login/login.qnt"))+`"`)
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

// TestManual puts the bugs of the manual into its shop. The tests of the shop must fail as the manual says.
func TestManual(t *testing.T) {
	if _, err := exec.LookPath("go"); err != nil {
		t.Skip("there is no go command")
	}
	if testing.Short() {
		t.Skip("this compiles a program")
	}
	repo, err := filepath.Abs("..")
	if err != nil {
		t.Fatal(err)
	}
	read := func(path string) string {
		t.Helper()
		b, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(b)
	}
	dir := t.TempDir()
	const example = "../manual/examples/tickets/"
	files := map[string]string{
		"go.mod": "module example.com/tickets\n\ngo 1.27\n\nrequire github.com/ymmt2005/goint v0.0.0\n\nreplace github.com/ymmt2005/goint => " + filepath.ToSlash(repo) + "\n",
		"go.sum": read("../go.sum"),
	}
	for _, name := range []string{"shop.go", "shop_test.go", "refusals_test.go", "tickets.qnt", "tickets_histories.qnt"} {
		files[name] = read(example + name)
	}
	write := func(name, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for name, text := range files {
		write(name, text)
	}
	// The failures of the page, in its order.
	failures := strings.Split(read("../manual/src/go.md"), "```text\n")[1:]
	bugs := []struct{ old, new string }{
		{"	if s.sold >= s.Seats {\n		return false, nil\n	}\n", ""},
		{`s.page[buyer] != "Paying"`, `s.page[buyer] == ""`},
	}
	if len(failures) != len(bugs) {
		t.Fatalf("the manual shows %d failures, want %d", len(failures), len(bugs))
	}
	for i, bug := range bugs {
		if strings.Count(files["shop.go"], bug.old) != 1 {
			t.Fatalf("the shop does not have this once:\n%s", bug.old)
		}
		write("shop.go", strings.Replace(files["shop.go"], bug.old, bug.new, 1))
		cmd := exec.Command("go", "test", ".")
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "GOFLAGS=-mod=mod", "GOPROXY=off", "GOWORK=off")
		out, err := cmd.CombinedOutput()
		shown, _, ok := strings.Cut(failures[i], "```")
		if err == nil || !ok {
			t.Fatalf("there is no failure, or the manual shows none\n%s", out)
		}
		// The lines must follow each other, since another history can have some of them, too. The page has no indents of go test, and another time.
		seconds := regexp.MustCompile(` \([0-9.]+s\)$`)
		plain := func(text string) (out string) {
			for line := range strings.Lines(text) {
				out += seconds.ReplaceAllString(strings.TrimSpace(line), "") + "\n"
			}
			return out
		}
		if !strings.Contains(plain(string(out)), plain(shown)) {
			t.Errorf("go test does not say this:\n%s\nIt says:\n%s", shown, out)
		}
	}
}
