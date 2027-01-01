package main

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/datafile"
)

// tree writes files into a new directory.
func tree(t *testing.T, files map[string]string) (dir string) {
	t.Helper()
	dir = t.TempDir()
	for name, text := range files {
		write(t, filepath.Join(dir, filepath.FromSlash(name)), text)
	}
	return dir
}

func write(t *testing.T, path, text string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
		t.Fatal(err)
	}
}

const (
	numbersSpec = "module numbers {\n  pure val cases = [1, 2]\n}\n"
	numbersData = "{\"version\": 1, \"cases\": [\n1,\n2\n]}\n"
)

func numbersList(out string) string {
	return "testdata:\n  - module: numbers\n    out: " + out + "\n"
}

func TestGenerate(t *testing.T) {
	dir := tree(t, map[string]string{
		".git/HEAD":          "",
		"a/b/goint.yaml":     numbersList("code/testdata/quint/n.json"),
		"a/b/numbers.qnt":    numbersSpec,
		"c/goint.yaml":       numbersList("c/data.json"),
		"c/numbers.qnt":      numbersSpec,
		"other/.git/HEAD":    "",
		"other/goint.yaml":   "this is no list",
		".hidden/goint.yaml": "this is no list",
		"_x/goint.yaml":      "this is no list",
		"vendor/goint.yaml":  "this is no list",
		"c/.#numbers.qnt":    "this is no spec",
		// A worktree has a file here.
		"tree/.git":       "gitdir: elsewhere",
		"tree/goint.yaml": "this is no list",
	})
	out, plain := filepath.Join(dir, "code/testdata/quint/n.json"), filepath.Join(dir, "c/data.json")
	all := filepath.Join(dir, "...")
	expect := func(want int, texts []string, args ...string) {
		t.Helper()
		code, stdout, stderr := goint(t, append([]string{"generate"}, args...)...)
		if code != want {
			t.Fatalf("%v: exit code %d, want %d\n%s%s", args, code, want, stdout, stderr)
		}
		for _, text := range texts {
			if !strings.Contains(stdout+stderr, text) {
				t.Errorf("%v: no %q in\n%s%s", args, text, stdout, stderr)
			}
		}
	}
	has := func(path, want string) {
		t.Helper()
		if b, _ := os.ReadFile(path); string(b) != want {
			t.Errorf("%s has %q, want %q", path, b, want)
		}
	}

	expect(exitNo, []string{"n.json: the file is not there", "data.json: the file is not there"}, all, "-check")
	has(out, "")
	expect(0, []string{"n.json: 2 cases, written", "data.json: 2 cases, written"}, all)
	has(out, numbersData)
	has(plain, numbersData)
	expect(0, []string{"n.json: 2 cases, up to date"}, all)
	expect(0, []string{"n.json: 2 cases, up to date"}, all, "-check")

	windows := strings.ReplaceAll(numbersData, "\n", "\r\n")
	write(t, out, windows)
	expect(0, []string{"n.json: 2 cases, up to date"}, all, "--check")
	expect(0, []string{"n.json: 2 cases, up to date"}, all)
	has(out, windows)

	write(t, filepath.Join(dir, "a/b/numbers.qnt"), strings.Replace(numbersSpec, "2", "3", 1))
	expect(exitNo, []string{"n.json: not up to date", "data.json: 2 cases, up to date"}, all, "-check")
	has(out, windows)
	expect(0, []string{"n.json: 2 cases, written"}, filepath.Join(dir, "a/b"))
	has(out, strings.Replace(numbersData, "2", "3", 1))

	write(t, filepath.Join(dir, "a/b/goint.yaml"), numbersList("code/testdata/quint/new.json"))
	expect(0, []string{"new.json: 2 cases, written"}, filepath.Join(dir, "a", "..."))

	// Two entries must not write the same file.
	write(t, filepath.Join(dir, "c/goint.yaml"), numbersList("code/testdata/quint/new.json"))
	expect(exitNoAnswer, []string{"the modules numbers and numbers both write code/testdata/quint/new.json"}, all, "-check")
	write(t, filepath.Join(dir, "c/goint.yaml"), "models:\n  - module: other\n")
	expect(exitNoAnswer, []string{"no list has testdata"}, filepath.Join(dir, "c"))
	expect(0, nil, all, "-check")
	expect(exitNoAnswer, []string{"there is no directory"}, all, "--root="+filepath.Join(dir, "none"))
	// A directory is in the way.
	write(t, filepath.Join(dir, "a/b/goint.yaml"), numbersList("a.json"))
	write(t, filepath.Join(dir, "a.json", "file"), "")
	expect(exitNoAnswer, nil, all)
}

// TestGenerateWithoutRepository checks that goint does not guess where the paths start.
func TestGenerateWithoutRepository(t *testing.T) {
	dir := tree(t, map[string]string{"goint.yaml": numbersList("n.json"), "numbers.qnt": numbersSpec})
	for d := dir; d != filepath.Dir(d); d = filepath.Dir(d) {
		if _, err := os.Stat(filepath.Join(d, ".git")); err == nil {
			t.Skip("the directory for tests is in a repository")
		}
	}
	code, _, stderr := goint(t, "generate", dir)
	if code != exitNoAnswer || !strings.Contains(stderr, "say with --root which one is the root of the repository") {
		t.Errorf("exit code %d, %s", code, stderr)
	}
	if code, stdout, stderr := goint(t, "generate", dir, "-root", dir); code != 0 {
		t.Errorf("exit code %d, %s%s", code, stdout, stderr)
	}
}

// TestSameList checks that a list counts once, however many arguments lead to it, and in every order.
func TestSameList(t *testing.T) {
	dir := tree(t, map[string]string{
		".git/HEAD":     "",
		"a/goint.yaml":  "models:\n  - module: numbers\ntestdata:\n  - module: numbers\n    out: a/testdata/quint/n.json\n",
		"a/numbers.qnt": "module numbers {\n  pure val cases = [1, 2]\n  var n: int\n  action init = n' = 0\n  //goint:mutant it moves\n  //@breaks zero\n  //@- n' = n\n  //@+ n' = 1\n  action step = n' = n\n  invariant zero = n == 0\n}\n",
	})
	arguments := []string{"a", "a/", "./a", "a/goint.yaml", "a/...", "./a/...", "...", "a/../a"}
	if err := os.Symlink(filepath.Join(dir, "a"), filepath.Join(dir, "link")); err == nil {
		arguments = append(arguments, "link", "link/...", "link/goint.yaml")
	} else {
		t.Logf("without links: %v", err)
	}
	t.Chdir(dir)
	check := func(args ...string) {
		t.Helper()
		if code, stdout, stderr := goint(t, append([]string{"check"}, args...)...); code != 0 || !strings.HasSuffix(stdout, " states)\n2 of 2 checks came out as they must\n") {
			t.Errorf("check %v: exit code %d\n%s%s", args, code, stdout, stderr)
		}
		if code, stdout, stderr := goint(t, append([]string{"generate"}, args...)...); code != 0 || strings.Count(stdout, "[ok]") != 1 {
			t.Errorf("generate %v: exit code %d\n%s%s", args, code, stdout, stderr)
		}
	}
	for _, a := range arguments {
		check(a)
		for _, b := range arguments {
			check(a, b)
		}
	}
}

// TestLinks checks that goint is at the place that a path leads to, and that each directory with a list counts. In each case, the result must be the same as without links.
func TestLinks(t *testing.T) {
	const holds, breaks = "n' = n", "n' = 1"
	spec := func(step string) string {
		return "module m {\n  pure val cases = [1, 2]\n  var n: int\n  action init = n' = 0\n  action step = " + step + "\n  invariant zero = n == 0\n}\n"
	}
	list := "models:\n  - module: m\ntestdata:\n  - module: m\n    out: data/n.json\n"
	dir := tree(t, map[string]string{
		"home/.git/HEAD": "", "repo/.git/HEAD": "", "third/.git/HEAD": "",
		"repo/specs/goint.yaml": list, "repo/specs/m.qnt": spec(holds), "repo/specs/in/readme": "",
		"repo/b/goint.yaml": list, "repo/b/m.qnt": spec(holds),
		"home/b/goint.yaml": list, "home/b/m.qnt": spec(breaks),
		"third/c/m.qnt": spec(breaks),
	})
	at := func(p string) string { return filepath.Join(dir, filepath.FromSlash(p)) }
	for name, to := range map[string]string{"home/specs": "../repo/specs", "third/c/goint.yaml": "../../repo/specs/goint.yaml", "outside": "repo/specs"} {
		if err := os.Symlink(filepath.FromSlash(to), at(name)); err != nil {
			t.Skipf("without links: %v", err)
		}
	}
	// up is where ../ leads to from home/specs: out of the directory that the link leads to, or on Windows back in the text of the path.
	up, upHolds, upBreaks := "repo", 1, 0
	if runtime.GOOS == "windows" {
		up, upHolds, upBreaks = "home", 0, 1
	}
	holding := func(args ...string) (n, broken int) {
		t.Helper()
		_, stdout, stderr := goint(t, append([]string{"check", "--run=holds"}, args...)...)
		if stderr != "" {
			t.Errorf("check %v: %s", args, stderr)
		}
		return strings.Count(stdout, "[ok]"), strings.Count(stdout, "an invariant is false")
	}
	for _, c := range []struct {
		in         string
		args       []string
		ok, broken int
	}{
		// The list of c is a link, and it is about the spec in c.
		{".", []string{"repo/specs", "third/c"}, 1, 1}, {".", []string{"third/c", "repo/specs"}, 1, 1}, {".", []string{"third/..."}, 0, 1},
		{"home/specs", []string{"../b"}, upHolds, upBreaks}, {"home/specs", []string{"../b", at("home/b")}, upHolds, 1}, {"home/specs", []string{at("home/b"), "../b"}, upHolds, 1}, {"home/specs", []string{"../b", at("repo/b")}, 1, upBreaks},
		{".", []string{"outside", "home/specs", "repo/specs", "repo/specs/in/.."}, 1, 0},
	} {
		t.Chdir(at(c.in))
		if ok, broken := holding(c.args...); ok != c.ok || broken != c.broken {
			t.Errorf("in %s, check %v: %d hold and %d do not, want %d and %d", c.in, c.args, ok, broken, c.ok, c.broken)
		}
	}
	for _, c := range []struct{ in, arg, root string }{
		{".", "outside", "repo"}, {".", "home/specs", "repo"}, {"home/specs", ".", "repo"}, {"home/specs", "../b", up}, {"home", "specs/...", "repo"}, {"outside", "", "repo"},
		{"home/specs", at("home/b"), "home"}, {".", "third/c", "third"},
	} {
		t.Chdir(at(c.in))
		code, stdout, stderr := goint(t, strings.Fields("generate "+c.arg)...)
		for _, root := range []string{"home", "repo", "third"} {
			if _, err := os.Stat(at(root + "/data/n.json")); (err == nil) != (root == c.root) || code != 0 {
				t.Errorf("in %s, generate %s: exit code %d, and in %s: %v\n%s%s", c.in, c.arg, code, root, err, stdout, stderr)
			}
			if err := os.RemoveAll(at(root + "/data")); err != nil {
				t.Fatal(err)
			}
		}
	}
}

// TestMutantThroughLink checks that a mutant changes a file however an import leads to it.
func TestMutantThroughLink(t *testing.T) {
	dir := tree(t, map[string]string{
		"specs/goint.yaml": "models:\n  - module: m\n",
		"specs/base.qnt":   "module base {\n  //goint:mutant more\n  //@breaks zero\n  //@- 0\n  //@+ 1\n  pure val N = 0\n}\n",
	})
	from := []string{"./base", "../specs/base", "../specs/../specs/base"}
	if err := os.Symlink("specs", filepath.Join(dir, "alias")); err == nil {
		from = append(from, "../alias/base")
	}
	for _, f := range from {
		write(t, filepath.Join(dir, "specs/m.qnt"), "module m {\n  import base.* from \""+f+"\"\n  var n: int\n  action init = n' = N\n  action step = n' = n\n  invariant zero = n == 0\n}\n")
		if code, stdout, stderr := goint(t, "check", filepath.Join(dir, "specs")); code != 0 {
			t.Errorf("from %s: exit code %d\n%s%s", f, code, stdout, stderr)
		}
	}
	// Another file with the same name stays as it is.
	write(t, filepath.Join(dir, "other", "base.qnt"), "module twin {\n  pure val N = 0\n}\n")
	write(t, filepath.Join(dir, "specs/m.qnt"), "module m {\n  import base as b from \"./base\"\n  import twin.* from \"../other/base\"\n  var n: int\n  action init = n' = N\n  action step = n' = n\n  invariant zero = n == 0\n}\n")
	if code, stdout, stderr := goint(t, "check", filepath.Join(dir, "specs")); code != exitNo || !strings.Contains(stdout, "nothing breaks zero") {
		t.Errorf("with another file: exit code %d\n%s%s", code, stdout, stderr)
	}
}

// TestSharedSpec checks that a link to a spec, or to a list in the same directory, is that spec or list.
func TestSharedSpec(t *testing.T) {
	const base = "module base {\n  var n: int\n  //goint:mutant more\n  //@breaks zero\n  //@- n' = 0\n  //@+ n' = 1\n  action init = n' = 0\n  action step = n' = n\n  invariant zero = n == 0\n}\n"
	for name, files := range map[string]map[string]string{
		"a listed module": {"a/goint.yaml": "models:\n  - module: base\n"},
		"an import":       {"a/goint.yaml": "models:\n  - module: m\n", "a/m.qnt": "module m {\n  import base.* from \"./base\"\n  export base.*\n}\n"},
	} {
		files["common/base.qnt"] = base
		dir := tree(t, files)
		for link, to := range map[string]string{"a/base.qnt": "../common/base.qnt", "a/other.yaml": "goint.yaml"} {
			if err := os.Symlink(filepath.FromSlash(to), filepath.Join(dir, filepath.FromSlash(link))); err != nil {
				t.Skipf("without links: %v", err)
			}
		}
		t.Chdir(dir)
		for _, args := range []string{"./...", "./... a/other.yaml", "a/other.yaml ./..."} {
			if code, stdout, stderr := goint(t, append([]string{"check"}, strings.Fields(args)...)...); code != 0 || !strings.Contains(stdout, "2 of 2 checks came out as they must\n") {
				t.Errorf("%s, check %s: exit code %d\n%s%s", name, args, code, stdout, stderr)
			}
		}
	}
}

// TestMutantOfSharedSpec checks that one list is enough for a mutant, also if links put its spec next to lists in several directories.
func TestMutantOfSharedSpec(t *testing.T) {
	const base = "module base {\n  var n: int\n  //goint:mutant more\n  //@breaks zero\n  //@- n' = 0\n  //@+ n' = 1\n  action init = n' = 0\n  action step = n' = n\n  pure val cases = [1]\n}\n"
	const list = "models:\n  - module: m\n"
	// zero is only in a, so the list of b or common cannot check the mutant.
	model := func(invariant string) string {
		return "module m {\n  import base.* from \"./base\"\n  export base.*\n  invariant " + invariant + " = n == 0\n}\n"
	}
	for name, c := range map[string]struct {
		files map[string]string
		links []string
	}{
		"a model without the property":      {map[string]string{"b/goint.yaml": list, "b/m.qnt": model("other")}, []string{"a/base.qnt", "b/base.qnt"}},
		"the spec itself is next to a list": {map[string]string{"common/goint.yaml": list, "common/m.qnt": model("other")}, []string{"a/base.qnt"}},
		"only testdata":                     {map[string]string{"b/goint.yaml": "testdata:\n  - module: base\n    out: n.json\n"}, []string{"a/base.qnt", "b/base.qnt"}},
	} {
		t.Run(name, func(t *testing.T) {
			c.files["common/base.qnt"], c.files["a/goint.yaml"], c.files["a/m.qnt"] = base, list, model("zero")
			dir := tree(t, c.files)
			for _, link := range c.links {
				if err := os.Symlink(filepath.FromSlash("../common/base.qnt"), filepath.Join(dir, filepath.FromSlash(link))); err != nil {
					t.Skipf("without links: %v", err)
				}
			}
			t.Chdir(dir)
			if _, stdout, stderr := goint(t, "check", "./..."); strings.Count(stdout, "mutant \"more\" breaks zero") != 1 || strings.Contains(stdout, "nothing checks the mutant") {
				t.Errorf("%s%s", stdout, stderr)
			}
			// Without the list of a, nothing checks it.
			if err := os.Remove("a/goint.yaml"); err != nil {
				t.Fatal(err)
			}
			if _, stdout, stderr := goint(t, "check", "./..."); strings.Count(stdout, "nothing checks the mutant") != 1 {
				t.Errorf("without the list of a:\n%s%s", stdout, stderr)
			}
		})
	}
}

// TestDataElsewhere is TestDataOfModel for specs in a directory without a list.
func TestDataElsewhere(t *testing.T) {
	const good = "module good {\n  %s\n  var n: int\n  action init = n' = 0\n  action step = n' = n\n  observation zero = n == 0\n}\n"
	const list = "models:\n  - module: good\n"
	const data = "module user {\n  %s\n  pure val cases = [1]\n}\n"
	const tests = "module user {\n  %s\n  run oneTest = assert(true)\n}\n"
	for _, property := range []string{"invariant small = n < 3", "observation small = n < 3", ""} {
		for _, imports := range []string{`import design as d from "../specs/design"`, `import design.* from "../specs/design"`, `import between as b from "../specs/between"`} {
			for _, model := range []string{"", `import design as my_d from "../specs/design"`, `import between as my_b from "../specs/between"`} {
				for _, kind := range []string{"data", "data beside the model", "tests"} {
					files := map[string]string{
						"specs/design.qnt":  "module design {\n  var n: int\n  action init = n' = 0\n  action step = n' = n + 1\n  " + property + "\n}\n",
						"specs/between.qnt": "module between {\n  import design as d from \"./design\"\n}\n",
						// Its own tests are enough.
						"specs/tested.qnt":   "module tested {\n  var n: int\n  action init = n' = 0\n  action step = n' = n\n  invariant same = n == 0\n  run aTest = init.then(step)\n}\n",
						"specs/.#design.qnt": "this is no spec",
						"specs/use.qnt":      "module use {\n  import between as b from \"./between\"\n  run aTest = assert(true)\n}\n",
						"service/good.qnt":   fmt.Sprintf(good, model),
						"service/goint.yaml": list + strings.Replace(numbersList("n.json"), "numbers", "user", 1),
					}
					switch kind {
					case "data":
						files["service/user.qnt"] = fmt.Sprintf(data, imports)
					case "data beside the model":
						files["service/good.qnt"] = fmt.Sprintf(data, imports) + files["service/good.qnt"]
					case "tests":
						files["service/goint.yaml"] = list
						files["tests/user.qnt"] = fmt.Sprintf(tests, imports)
					}
					code, stdout, stderr := goint(t, "check", tree(t, files)+"/...")
					want := property != "" && model == ""
					if strings.Contains(stdout, "design.qnt: no model of a list uses this file") != want || (code == exitNo) != want || code == exitNoAnswer || strings.Contains(stdout, "between.qnt:") {
						t.Errorf("%s with %s, %q, model %q: exit code %d\n%s%s", kind, imports, property, model, code, stdout, stderr)
					}
				}
			}
		}
	}
}

// TestUnreadable checks the exit code for a spec that goint cannot read. It is no mistake in the spec.
func TestUnreadable(t *testing.T) {
	dir := tree(t, map[string]string{".git/HEAD": "", "goint.yaml": "models:\n  - module: numbers\n" + numbersList("n.json"), "numbers.qnt": numbersSpec})
	if err := os.Symlink("none", filepath.Join(dir, "more.qnt")); err != nil {
		t.Skipf("without links: %v", err)
	}
	for _, command := range []string{"check", "generate"} {
		if code, stdout, stderr := goint(t, command, dir); code != exitNoAnswer || !strings.Contains(stderr, "more.qnt") {
			t.Errorf("%s: exit code %d\n%s%s", command, code, stdout, stderr)
		}
	}
}

// TestDataOfModel checks that testdata does not hide from goint check what nobody checks: a model, or an invariant in it, that no list has.
func TestDataOfModel(t *testing.T) {
	const design = "module design {\n  pure val cases = [1]\n  var n: int\n  action init = n' = 0\n  action step = n' = n + 1\n  %s small = n < 3\n}\n"
	const other = "module good {\n  var n: int\n  action init = n' = 0\n  action step = n' = n\n  observation zero = n == 0\n}\n"
	const instance = "module instance {\n  import design as d from \"./design\"\n  pure val cases = [1]\n  var n: int\n  action init = n' = 1\n  action step = n' = n\n  observation one = n == 1\n}\n"
	const data = "module data {\n  import design.* from \"./design\"\n  export design.*\n}\n"
	for _, qualifier := range []string{"invariant", "observation"} {
		for _, module := range []string{"instance", "data"} {
			dir := tree(t, map[string]string{
				"design.qnt": fmt.Sprintf(design, qualifier), "good.qnt": other, "data.qnt": data, "instance.qnt": instance, "goint.yaml": "models:\n  - module: good\n" + strings.Replace(numbersList("n.json"), "numbers", module, 1),
			})
			for _, args := range []string{dir, dir + "/..."} {
				if code, stdout, stderr := goint(t, "check", args); code != exitNo || !strings.Contains(stdout, "the list does not have the module design") || strings.Contains(stdout, "the list does not have the module "+module) {
					t.Errorf("testdata with %s, %s: exit code %d\n%s%s", module, qualifier, code, stdout, stderr)
				}
			}
		}
	}
}

// TestProgram checks that an entry with a program has no data, whatever the program is.
func TestProgram(t *testing.T) {
	for _, program := range []string{"./gen", "''"} {
		dir := tree(t, map[string]string{"goint.yaml": numbersList("n.json") + "    program: " + program + "\n", "numbers.qnt": numbersSpec})
		if code, stdout, stderr := goint(t, "generate", dir, "--root", dir); code != exitNo || !strings.Contains(stdout, "Take the key program away") {
			t.Errorf("%s: exit code %d\n%s%s", program, code, stdout, stderr)
		}
	}
}

// TestGenerateMistakes checks that a mistake in one spec does not hide the results of others.
func TestGenerateMistakes(t *testing.T) {
	for name, c := range map[string][2]string{
		"a syntax error":     {"module wrong { pure val cases = [1 }", "wrong.qnt:1:36: [QNT000]"},
		"a wrong name":       {"module wrong { pure val cases = [none] }", "Name 'none' not found"},
		"a wrong type":       {"module wrong { pure val cases = [1 + true] }", "[QNT000]"},
		"the same module":    {numbersSpec, "both have the module numbers"},
		"an import":          {"module wrong {\n  import far.* from \"../far/far\"\n  pure val cases = [N]\n}", "far.qnt:1:"},
		"a failure":          {"module wrong { pure val cases = [1 / 0] }", "Division by zero"},
		"a file not there":   {"module wrong {\n  import far.* from \"./none\"\n  pure val cases = [N]\n}", "none"},
		"nothing in a table": {"module wrong { pure val cases = { a: Set(), b: [1] } }", "cases.a is empty"},
	} {
		dir := tree(t, map[string]string{
			".git/HEAD":     "",
			"a/goint.yaml":  "testdata:\n  - module: wrong\n    out: a.json\n",
			"a/numbers.qnt": numbersSpec,
			"a/wrong.qnt":   c[0],
			"b/goint.yaml":  numbersList("b.json"),
			"b/numbers.qnt": numbersSpec,
			"far/far.qnt":   "module far { pure val N = [1 }",
		})
		code, stdout, stderr := goint(t, "generate", filepath.Join(dir, "..."))
		if code != exitNo || !strings.Contains(stdout, "[failure] a.json: ") || !strings.Contains(stdout, c[1]) || !strings.Contains(stdout, "[ok] b.json: 2 cases, written") || stderr != "" {
			t.Errorf("%s: exit code %d\n%s%s", name, code, stdout, stderr)
		}
	}
}

// TestGenerateUnchecked checks that goint names the invariants that it has not checked for histories, as goint check does.
func TestGenerateUnchecked(t *testing.T) {
	dir := tree(t, map[string]string{
		"goint.yaml": "models:\n  - module: runs\n    init: historyInit\n    step: historyStep\ntestdata:\n  - module: runs\n    histories: true\n    out: runs.json\n",
		"runs.qnt": `module design {
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
  invariant small = n < 2
}
module runs {
  import design as d
  action historyInit = d::init
  action historyStep = d::step
  invariant positive = d::n >= 0
}`,
	})
	const line = "    not checked by these names, since an import hides them or gives them a prefix: d::small\n"
	for _, args := range [][]string{{"check", dir}, {"generate", dir, "-root", dir}} {
		if _, stdout, stderr := goint(t, args...); !strings.Contains(stdout, line) {
			t.Errorf("%v: no %q in\n%s%s", args, line, stdout, stderr)
		}
	}
}

// TestOneKind checks lists that have nothing for one of the commands.
func TestOneKind(t *testing.T) {
	dir := tree(t, map[string]string{"goint.yaml": numbersList("n.json"), "numbers.qnt": numbersSpec})
	if code, stdout, stderr := goint(t, "generate", dir, "-root", dir); code != 0 {
		t.Errorf("generate: exit code %d\n%s%s", code, stdout, stderr)
	}
	if code, stdout, stderr := goint(t, "check", dir); code != exitNoAnswer || stderr != "goint check: no list has models\n" {
		t.Errorf("check: exit code %d\n%s%s", code, stdout, stderr)
	}
	// Something that no list has must not stay unseen.
	write(t, filepath.Join(dir, "more.qnt"), "module more {\n  var n: int\n  action init = n' = 0\n  action step = n' = n\n  invariant zero = n == 0\n}")
	if code, stdout, stderr := goint(t, "check", dir); code != exitNo || !strings.Contains(stdout, "[failure]") {
		t.Errorf("check with a model that is not in the list: exit code %d\n%s%s", code, stdout, stderr)
	}
}

// TestSameFile checks that two lists of a repository cannot write files that are one on some system, and that two repositories do not matter to each other.
func TestSameFile(t *testing.T) {
	for other, clash := range map[string]bool{"out/n.json": true, "out/N.json": true, "OUT/n.json": true, "out/n.json.json": false, "n.json": false} {
		for _, git := range []string{".git/HEAD", "b/.git/HEAD"} {
			dir := tree(t, map[string]string{
				".git/HEAD": "", git: "", "a/goint.yaml": numbersList("out/n.json"), "a/numbers.qnt": numbersSpec, "b/goint.yaml": numbersList(other), "b/numbers.qnt": numbersSpec,
			})
			want := 0
			if clash && git == ".git/HEAD" {
				want = exitNoAnswer
			}
			code, stdout, stderr := goint(t, "generate", filepath.Join(dir, "a"), filepath.Join(dir, "b"))
			if code != want || want != 0 && !strings.Contains(stderr, other) {
				t.Errorf("%s with %s: exit code %d, want %d\n%s%s", other, git, code, want, stdout, stderr)
			}
		}
	}
}

// TestGenerateSteps checks the limit on the steps of histories, and what goint says about it.
func TestGenerateSteps(t *testing.T) {
	const list = "testdata:\n  - module: m\n    histories: true\n    out: m.json\n"
	dir := tree(t, map[string]string{"m.qnt": `module m {
  var a: int
  var b: int
  action historyInit = all { a' = 0, b' = 0 }
  action more = all { a < 5, a' = a + 1, b' = b }
  action other = all { b < 5, a' = a, b' = b + 1 }
  action historyStep = any { more, other }
}`, "all.yaml": list, "some.yaml": list + "    maxSteps: 40\n", "few.yaml": list + "    maxSteps: 4\n", "sample.yaml": list + "    maxStates: 9\n", "memory.yaml": strings.Replace(list, "module: m", "module: grid", 1) + "    maxStates: 1000000\n",
		"grid.qnt":   "module grid {\n  var a: int\n  var b: int\n  action historyInit = all { a' = 0, b' = 0 }\n  action historyStep = any { all { a < 600, a' = a + 1, b' = b }, all { b < 600, a' = a, b' = b + 1 } }\n}",
		"large.yaml": strings.Replace(list, "module: m", "module: large", 1), "large.qnt": `module large {
  var text: List[int]
  action historyInit = text' = []
  action historyStep = all { text.length() < 1, text' = range(0, 200000) }
}`, "pairs.yaml": strings.Replace(list, "module: m", "module: pairs", 1), "pairs.qnt": "module pairs {\n  var a: int\n  var b: int\n  action historyInit = all { a' = 0, b' = 0 }\n  action right = all { a < 200, a' = a + 1, b' = b }\n  action up = all { b < 200, a' = a, b' = b + 1 }\n  action historyStep = any { right, up }\n}", "start.yaml": strings.Replace(list, "module: m", "module: start", 1) + "    maxStates: 9\n",
		"start.qnt": "module start {\n  var n: int\n  action historyInit = { nondet k = 1.to(3000).oneOf() n' = k }\n  action historyStep = n' = n\n}"})
	const warning = "\n  [warning] The model is too large to choose from all of its steps."
	const hint = "Set maxStates of this entry"
	for _, c := range []struct {
		list  string
		code  int
		want  string
		flags []string
	}{
		{"all", 0, "from 36 states, written\n", nil},
		// The file is right, so the message must not say that the spec has changed without a word about the limit.
		{"all", exitNo, "goint stopped at --max-states=9, and compared random runs", []string{"--max-states=9", "-check"}},
		{"some", 0, "% of the pairs of facts do not fit into 40 steps. ", nil},
		{"few", exitNo, "Set maxSteps to 16 or more", nil},
		{"large", 0, "1 MB, written\n", nil},
		{"pairs", 0, "% of the pairs of facts do not fit into 100000 steps. Set maxSteps to 120200 to have all of them, or to 100000 to accept this.\n  Most facts come from ", nil},
		{"pairs", 0, ", up to date\n  [warning] ", []string{"-check"}},
		{"sample", 0, warning, nil},
		{"all", 0, warning, []string{"--max-states=9"}},
		{"start", exitNo, "goint stopped at maxStates: 9, so there is no data", nil},
		{"memory", 0, "\n  The memory was not enough.", []string{"--max-memory=0.045"}},
	} {
		code, stdout, stderr := goint(t, append([]string{"generate", filepath.Join(dir, c.list+".yaml"), "--root", dir}, c.flags...)...)
		if code != c.code || !strings.Contains(stdout, c.want) || strings.Contains(stdout, hint) != (c.want == warning && c.list == "all") {
			t.Errorf("%s: exit code %d, want %d with %q\n%s%s", c.list, code, c.code, c.want, stdout, stderr)
		}
	}
}

// TestGenerateMemory checks that a module gets a second try if the memory is not enough, and only then. The output is the same after both, so this counts how often goint reads the spec.
func TestGenerateMemory(t *testing.T) {
	dir := tree(t, map[string]string{"m.qnt": `module m {
  var n: int
  action historyInit = n' = 0
  action historyStep = all { n < 9, n' = n + 1 }
}`, "goint.yaml": "testdata:\n  - module: m\n    histories: true\n    out: m.json\n"})
	// goint knows how much is in use only after a collection. From here on, that is more than the limits below, so it does not matter when the next one runs.
	runtime.GC()
	for _, c := range []struct {
		states int
		heap   uint64
		tries  int
		want   string
	}{
		{0, 0, 1, ""},
		{2, 0, 1, "goint stopped at --max-states=2, so there is no data"},
		{0, 1, 2, "goint stopped at --max-memory=1, so there is no data"},
	} {
		// With only one, there would be no second try, since nothing else used the memory in the first.
		tries := make([]int, 2)
		var jobs []*dataJob
		for i := range tries {
			jobs = append(jobs, &dataJob{Options: datafile.Options{File: filepath.Join(dir, "m.qnt"), Module: "m", Histories: true, Read: func(path string) ([]byte, error) {
				tries[i]++
				return os.ReadFile(path)
			}}})
		}
		for i, a := range makeAll(t.Context(), jobs, verification{maxStates: c.states, maxMemory: gigabyte}, c.heap) {
			got := ""
			if a.err != nil {
				got = a.err.Error()
			}
			if got != c.want || tries[i] != c.tries || (a.data != nil) != (c.want == "") {
				t.Errorf("%d states and a heap of %d: got %q after %d tries, want %q after %d", c.states, c.heap, got, tries[i], c.want, c.tries)
			}
		}
	}
	// The limit on the command line gets there, too.
	code, stdout, stderr := goint(t, "generate", dir, "--root", dir, "--max-memory=0.000001")
	if code != exitNo || !strings.Contains(stdout, "goint stopped at --max-memory=1e-06, so there is no data") {
		t.Errorf("exit code %d\n%s%s", code, stdout, stderr)
	}
}
