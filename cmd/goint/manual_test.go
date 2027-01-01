package main

import (
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
)

const manual = "../../manual/"

var (
	// calls finds the calls of goint. The comment before one has the directory under manual/examples, and the exit code unless it is 0.
	calls = regexp.MustCompile("(<!-- in ([\\w/.]+)(?:, exit code (\\d))? -->\n```console\n)\\$ (goint .*)\n((?:[^`\n].*\n|\n)*)```\n")
	// keyTables finds the tables of the keys of goint.yaml. The comment before one says which object of goint.schema.json they are from.
	keyTables = regexp.MustCompile(`(<!-- keys of (\w+) -->\n)((?:\|.*\n)*)`)
	// arguments splits a command as a shell does, as far as the manual needs it.
	arguments = regexp.MustCompile(`'[^']*'|\S+`)
	anyCall   = regexp.MustCompile(`(?m)^\s*\$ goint `)
	// includes finds the files that mdBook puts into a page. It goes on without a file or an anchor that is not there.
	includes = regexp.MustCompile(`\{\{#include ([^:}]+)(?::([a-z]\w*))?[\d:]*\}\}`)
	// repoLinks and siteLinks find the links to this repository and to the manual, which the check of the links in CI leaves out.
	repoLinks = regexp.MustCompile(`https://github\.com/ymmt2005/goint/(?:blob|tree)/main/([\w./-]+)`)
	siteLinks = regexp.MustCompile(`https://ymmt2005\.github\.io/goint/([\w-]+)\.html(?:#([\w-]+))?`)
	pageLinks = regexp.MustCompile(`\]\(([\w-]+\.md)\)`)
)

// TestManual runs the examples of the manual, and compares its tables with the schema. With UPDATE=1, it writes what is right into the pages.
func TestManual(t *testing.T) {
	pages, err := filepath.Glob(manual + "src/*.md")
	if err != nil {
		t.Fatal(err)
	}
	examples, err := filepath.Abs(manual + "examples")
	if err != nil {
		t.Fatal(err)
	}
	listed := map[string]bool{"SUMMARY.md": true}
	ran, tables := 0, 0
	for _, page := range pages {
		b, err := os.ReadFile(page)
		if err != nil {
			t.Fatal(err)
		}
		text := string(b)
		if filepath.Base(page) == "SUMMARY.md" {
			for _, m := range pageLinks.FindAllStringSubmatch(text, -1) {
				listed[m[1]] = true
			}
		}
		// A call without a comment would never run.
		if n, all := len(calls.FindAllString(text, -1)), len(anyCall.FindAllString(text, -1)); n != all {
			t.Errorf("%s: %d of %d calls say where they run", page, n, all)
		}
		if n, all := len(includes.FindAllString(text, -1)), strings.Count(text, "{{#"); n != all {
			t.Errorf("%s: %d of %d includes are in a form that this test knows", page, n, all)
		}
		for _, m := range includes.FindAllStringSubmatch(text, -1) {
			b, err := os.ReadFile(filepath.Join(filepath.Dir(page), m[1]))
			if err != nil {
				t.Errorf("%s: %v", page, err)
			} else if m[2] != "" && (!strings.Contains(string(b), "ANCHOR: "+m[2]+"\n") || !strings.Contains(string(b), "ANCHOR_END: "+m[2]+"\n")) {
				t.Errorf("%s: %s has no anchor %s", page, m[1], m[2])
			}
		}
		checkLinks(t, page, text)
		want := calls.ReplaceAllStringFunc(text, func(block string) string {
			ran++
			m := calls.FindStringSubmatch(block)
			got := runIn(t, filepath.Join(examples, m[2]), m[4], m[3])
			if timing.ReplaceAllString(got, "") == timing.ReplaceAllString(m[5], "") {
				return block
			}
			return m[1] + "$ " + m[4] + "\n" + got + "```\n"
		})
		want = keyTables.ReplaceAllStringFunc(want, func(table string) string {
			tables++
			m := keyTables.FindStringSubmatch(table)
			return m[1] + keysOf(t, m[2])
		})
		if want == text {
			continue
		}
		if os.Getenv("UPDATE") != "" {
			if err := os.WriteFile(page, []byte(want), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		t.Errorf("%s is out of date. This is right:\n%s", page, want)
	}
	for _, page := range pages {
		if !listed[filepath.Base(page)] {
			t.Errorf("SUMMARY.md does not have %s", page)
		}
	}
	if ran < 15 || tables < 3 {
		t.Errorf("only %d calls and %d tables", ran, tables)
	}
}

// checkLinks says which links to this repository and to the manual lead nowhere.
func checkLinks(t *testing.T, name, text string) {
	t.Helper()
	for _, m := range repoLinks.FindAllStringSubmatch(text, -1) {
		if _, err := os.Stat("../../" + m[1]); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	for _, m := range siteLinks.FindAllStringSubmatch(text, -1) {
		if page, err := document(manual + "src/" + m[1] + ".md"); err != nil {
			t.Errorf("%s: %v", name, err)
		} else if !hasAnchor(page, m[2]) {
			t.Errorf("%s: %s has no heading for #%s", name, m[1], m[2])
		}
	}
}

var (
	codeBlocks = regexp.MustCompile("(?ms)^```.*?^```")
	headings   = regexp.MustCompile(`(?m)^#+ (.*)$`)
	dropped    = regexp.MustCompile(`[^\p{L}\p{N}_ -]`)
)

// document reads a page without its blocks of code.
func document(path string) (string, error) {
	b, err := os.ReadFile(path)
	return codeBlocks.ReplaceAllString(strings.ReplaceAll(string(b), "\r\n", "\n"), ""), err
}

// hasAnchor says whether a link can lead to an anchor of the page. GitHub and mdBook make them from the headings in the same way.
func hasAnchor(page, anchor string) bool {
	return anchor == "" || strings.Contains(page, `<a id="`+anchor+`">`) || slices.ContainsFunc(headings.FindAllStringSubmatch(page, -1), func(h []string) bool {
		return strings.ReplaceAll(dropped.ReplaceAllString(strings.ToLower(h[1]), ""), " ", "-") == anchor
	})
}

// TestManualLinks checks the links to the manual from elsewhere.
func TestManualLinks(t *testing.T) {
	names := []string{"README.md", "goint.schema.json", "docs/design.md", "mbt/mbt.go", "cmd/goint/generate.go", "internal/suite/suite.go", "examples/login/README.md", "oss/README.md"}
	notes, err := filepath.Glob("../../docs/releases/*.md")
	if err != nil || len(notes) == 0 {
		t.Fatalf("there are no release notes: %v", err)
	}
	for _, path := range notes {
		names = append(names, "docs/releases/"+filepath.Base(path))
	}
	for _, name := range names {
		b, err := os.ReadFile("../../" + name)
		if err != nil {
			t.Fatal(err)
		}
		if !siteLinks.Match(b) && !strings.HasPrefix(name, "docs/releases/") {
			t.Errorf("%s has no link to the manual", name)
		}
		checkLinks(t, name, string(b))
	}
}

// TestRelativeLinks checks the links between documents and between the pages of the manual, also those to a heading.
func TestRelativeLinks(t *testing.T) {
	read := func(path string) string {
		page, err := document(path)
		if err != nil {
			t.Fatal(err)
		}
		return page
	}
	var pages []string
	for _, pattern := range []string{"README.md", "docs/*.md", "*/README.md", "examples/*/README.md", "examples/*/*/README.md", "manual/src/*.md"} {
		found, err := filepath.Glob("../../" + pattern)
		if err != nil || len(found) == 0 {
			t.Fatalf("no page matches %s: %v", pattern, err)
		}
		pages = append(pages, found...)
	}
	links := 0
	for _, page := range pages {
		for _, m := range regexp.MustCompile(`\]\(([^)\s]+)\)`).FindAllStringSubmatch(read(page), -1) {
			if strings.Contains(m[1], "://") {
				continue
			}
			links++
			file, anchor, _ := strings.Cut(m[1], "#")
			target := page
			if file != "" {
				target = filepath.Join(filepath.Dir(page), file)
			}
			if _, err := os.Stat(target); err != nil {
				t.Errorf("%s: %v", page, err)
				continue
			}
			if anchor != "" && !hasAnchor(read(target), anchor) {
				t.Errorf("%s: %s has no heading for #%s", page, target, anchor)
			}
		}
	}
	if links < 100 {
		t.Errorf("there are only %d links", links)
	}
}

// TestManualHook makes commits with the hook of the manual.
func TestManualHook(t *testing.T) {
	for _, name := range []string{"git", "sh", "xargs", "go"} {
		if _, err := exec.LookPath(name); err != nil {
			t.Skip(err)
		}
	}
	page, err := os.ReadFile(manual + "src/ci.md")
	if err != nil {
		t.Fatal(err)
	}
	_, hook, _ := strings.Cut(string(page), "```sh\n")
	hook, _, ok := strings.Cut(hook, "```")
	if !ok {
		t.Fatal("the manual has no hook")
	}
	bin, dir := t.TempDir(), t.TempDir()
	if out, err := exec.Command("go", "build", "-o", bin, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	git := func(args ...string) (string, error) {
		cmd := exec.Command("git", append([]string{"-c", "user.name=a", "-c", "user.email=a@example.com"}, args...)...)
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "GIT_CONFIG_GLOBAL="+os.DevNull, "GIT_CONFIG_NOSYSTEM=1", "PATH="+bin+string(os.PathListSeparator)+os.Getenv("PATH"))
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	write := func(name, text string) {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := errors.Join(os.MkdirAll(filepath.Dir(path), 0o755), os.WriteFile(path, []byte(text), 0o755)); err != nil {
			t.Fatal(err)
		}
	}
	if out, err := git("init"); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	write(".git/hooks/pre-commit", hook)
	for _, c := range []struct{ name, text, mistake string }{
		{"notes.txt", "no spec", ""},
		{"right.qnt", "module right { val x = 1 }", ""},
		{"specs/ticket shop.qnt", "module shop { val x = 1 }", ""},
		{"specs/切符.qnt", "module shop { val x = 1 }", ""},
		{"-shop.qnt", "module shop { val x = 1 }", ""},
		{"-x.qnt", "module shop { val x = y }", "-x.qnt:1:23: [QNT404]"},
		{"-x.qnt", "module shop { val x = 1 }", ""},
		{"specs/ticket shop.qnt", "module shop { val x = y }", "ticket shop.qnt:1:23: [QNT404]"},
	} {
		write(c.name, c.text)
		if out, err := git("add", "."); err != nil {
			t.Fatalf("%v\n%s", err, out)
		}
		if out, err := git("commit", "-m", "a"); (err == nil) != (c.mistake == "") || !strings.Contains(out, c.mistake) {
			t.Errorf("%s: %v\n%s", c.name, err, out)
		}
	}
}

// TestManualPython runs the example of the manual for other languages. As the manual says, it must notice what is new in the data.
func TestManualPython(t *testing.T) {
	if err := exec.Command("python3", "--version").Run(); err != nil {
		t.Skip("there is no Python:", err)
	}
	for _, c := range []struct{ file, old, new, failed string }{
		{"", "", "", ""},
		{"prices.json", `"age":`, `"day": "Monday", "age":`, "test_price"},
		{"histories.json", `"sold": 0`, `"sold": 0, "waiting": 0`, "test_shop"},
		{"histories.json", `"b":`, `"seat": 1, "b":`, "test_shop"},
		{"histories.json", `"action": "pay"`, `"action": "cancel"`, "test_shop"},
		{"histories.json", `"answer": true`, `"answer": false`, "test_shop"},
	} {
		dir := t.TempDir()
		if err := os.CopyFS(dir, os.DirFS(manual+"examples/tickets")); err != nil {
			t.Fatal(err)
		}
		if c.file != "" {
			path := filepath.Join(dir, "testdata/quint", c.file)
			b, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(string(b), c.old) {
				t.Fatalf("%s has no %s", c.file, c.old)
			}
			if err := os.WriteFile(path, []byte(strings.ReplaceAll(string(b), c.old, c.new)), 0o600); err != nil {
				t.Fatal(err)
			}
		}
		cmd := exec.Command("python3", "-B", "-m", "unittest", "-v")
		cmd.Dir = dir
		b, err := cmd.CombinedOutput()
		if out := string(b); !strings.Contains(out, "Ran 2 tests") || (err == nil) != (c.failed == "") || c.failed != "" && !strings.Contains(out, "FAIL: "+c.failed) {
			t.Errorf("%s: %v\n%s", c.new, err, out)
		}
	}
}

// runIn returns what goint prints in a directory.
func runIn(t *testing.T, dir, line, code string) string {
	t.Helper()
	old, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Chdir(dir); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := os.Chdir(old); err != nil {
			t.Fatal(err)
		}
	}()
	var args []string
	for _, a := range arguments.FindAllString(line, -1)[1:] {
		args = append(args, strings.Trim(a, "'"))
	}
	got, stdout, stderr := goint(t, args...)
	if code == "" {
		code = "0"
	}
	if strconv.Itoa(got) != code {
		t.Errorf("%s: exit code %d, want %s", line, got, code)
	}
	// Windows has another separator in the paths.
	return filepath.ToSlash(stdout + stderr)
}

// object is a part of goint.schema.json.
type object struct {
	Description string     `json:"description"`
	Required    []string   `json:"required"`
	Properties  schemaKeys `json:"properties"`
}

// schemaKeys are the keys of an object, in the order of the file.
type schemaKeys []schemaKey

type schemaKey struct {
	name        string
	Description string `json:"description"`
	Deprecated  bool   `json:"deprecated"`
	Ref         string `json:"$ref"`
}

func (ps *schemaKeys) UnmarshalJSONFrom(d *jsontext.Decoder) error {
	if _, err := d.ReadToken(); err != nil {
		return err
	}
	for d.PeekKind() == '"' {
		name, err := d.ReadToken()
		if err != nil {
			return err
		}
		p := schemaKey{name: name.String()}
		if err := json.UnmarshalDecode(d, &p); err != nil {
			return err
		}
		*ps = append(*ps, p)
	}
	_, err := d.ReadToken()
	return err
}

// keysOf returns a table of the keys of an object in goint.schema.json, or of the whole file for the name list.
func keysOf(t *testing.T, name string) string {
	t.Helper()
	b, err := os.ReadFile("../../goint.schema.json")
	if err != nil {
		t.Fatal(err)
	}
	var list object
	var schema struct {
		Defs map[string]object `json:"$defs"`
	}
	if err := errors.Join(json.Unmarshal(b, &list), json.Unmarshal(b, &schema)); err != nil {
		t.Fatal(err)
	}
	of := schema.Defs[name]
	if name == "list" {
		of = list
	}
	if len(of.Properties) == 0 {
		t.Fatalf("the schema has no keys for %q", name)
	}
	out := "| Key | | Meaning |\n|---|---|---|\n"
	for _, p := range of.Properties {
		if p.Deprecated {
			continue
		}
		if p.Description == "" {
			p.Description = schema.Defs[strings.TrimPrefix(p.Ref, "#/$defs/")].Description
		}
		required := ""
		if slices.Contains(of.Required, p.name) {
			required = "Required"
		}
		out += fmt.Sprintf("| `%s` | %s | %s |\n", p.name, required, strings.ReplaceAll(p.Description, "|", `\|`))
	}
	return out
}
