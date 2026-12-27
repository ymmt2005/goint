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
	siteLinks = regexp.MustCompile(`https://ymmt2005\.github\.io/goint/([\w-]+)\.html`)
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
	if ran < 15 || tables < 4 {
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
		if _, err := os.Stat(manual + "src/" + m[1] + ".md"); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// TestManualLinks checks the links to the manual from elsewhere.
func TestManualLinks(t *testing.T) {
	for _, name := range []string{"README.md", "goint.schema.json", "PLAN.md", "mbt/mbt.go", "cmd/goint/generate.go", "examples/login/README.md"} {
		b, err := os.ReadFile("../../" + name)
		if err != nil {
			t.Fatal(err)
		}
		if name != "PLAN.md" && !siteLinks.Match(b) {
			t.Errorf("%s has no link to the manual", name)
		}
		checkLinks(t, name, string(b))
	}
}

// TestManualPython runs the example of the manual for other languages.
func TestManualPython(t *testing.T) {
	if err := exec.Command("python3", "--version").Run(); err != nil {
		t.Skip("there is no Python:", err)
	}
	cmd := exec.Command("python3", "-B", "-m", "unittest", "-v")
	cmd.Dir = manual + "examples/tickets"
	if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "Ran 2 tests") {
		t.Errorf("%v\n%s", err, out)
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
