package main

import (
	"cmp"
	"fmt"
	"io"
	"io/fs"
	"iter"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"

	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/paths"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/suite"
	"github.com/ymmt2005/goint/internal/syntax"
)

const listName = "goint.yaml"

// found is what the arguments of a command stand for. It has each file once, however many arguments lead to it.
type found struct {
	// lists are the paths of the lists.
	lists []string
	// specs are the .qnt files below the directories DIR of the arguments DIR/....
	specs []string
	// has has all files.
	has     map[place]bool
	numbers *paths.Numbers
}

// place is a file in a directory. The directory counts, since the same list in two of them, through a link, is about other specs.
type place struct{ dir, file int }

// add adds a file to a list of files, unless it is there under another name.
func (f *found) add(to *[]string, path string) error {
	var at place
	var err error
	if at.file, err = f.numbers.Of(path); err != nil {
		return noFile(path, err)
	}
	if at.dir, err = f.numbers.Of(filepath.Dir(path)); err != nil {
		return err
	}
	if !f.has[at] {
		f.has[at] = true
		*to = append(*to, path)
	}
	return nil
}

// findLists returns the lists that some arguments stand for: a directory, a file, or DIR/....
func findLists(args []string, numbers *paths.Numbers) (*found, error) {
	f := &found{has: map[place]bool{}, numbers: numbers}
	for _, arg := range args {
		dir, ok := strings.CutSuffix(filepath.ToSlash(arg), "...")
		if !ok || dir != "" && !strings.HasSuffix(dir, "/") {
			// From here on, ../ goes back in the text, as for the go command.
			arg = filepath.Clean(arg)
			if info, err := os.Stat(arg); err == nil && info.IsDir() {
				arg = filepath.Join(arg, listName)
			}
			if err := f.add(&f.lists, arg); err != nil {
				return nil, err
			}
			continue
		}
		dir = filepath.Clean(filepath.FromSlash(cmp.Or(dir, ".")))
		n, err := f.walk(dir)
		if err != nil {
			return nil, noFile(dir, err)
		}
		if n == 0 {
			return nil, fmt.Errorf("there is no %s below %s", listName, dir)
		}
	}
	return f, nil
}

// walk adds what is below a directory, and returns how many lists there are.
func (f *found) walk(root string) (lists int, err error) {
	// With a separator at the end, this also works for a symbolic link. Links below it do not count, as for the go command.
	if !os.IsPathSeparator(root[len(root)-1]) {
		root += string(filepath.Separator)
	}
	err = filepath.WalkDir(root, func(path string, e fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		name := e.Name()
		if e.IsDir() {
			if path == root {
				return nil
			}
			if name == "vendor" || name == "node_modules" || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") {
				return fs.SkipDir
			}
			// Another repository or worktree has its own lists. In a worktree, .git is a file.
			if _, err := os.Lstat(filepath.Join(path, ".git")); err == nil {
				return fs.SkipDir
			}
			return nil
		}
		switch {
		case strings.HasPrefix(name, "."):
		case name == listName:
			lists++
			return f.add(&f.lists, path)
		case filepath.Ext(name) == ".qnt":
			return f.add(&f.specs, path)
		}
		return nil
	})
	return lists, err
}

// unused returns the .qnt files that nothing uses: they have no listed module and no test, and no such file imports them. dirs are the directories with the lists.
//
// testdata and tests do not check the invariants and observations of what they import. So a file that has some is only used if a model imports it.
func (f *found) unused(dirs []*directory) ([]string, error) {
	var out []string
	used := map[int]bool{}
	// use notes the file of some modules, and those of all modules that they import. from says which modules of the file these are.
	use := func(path string, model bool, from func(*syntax.Module) bool) error {
		p, err := resolve.Load(path)
		if err != nil {
			out = append(out, err.Error())
			// The mistake is enough.
			p = &resolve.Program{}
		}
		file, err := f.numbers.Of(path)
		if err != nil {
			return err
		}
		used[file] = true
		imported := map[string]bool{}
		// Each module comes after those that it imports.
		for _, m := range slices.Backward(p.Modules) {
			if !imported[m.Name] && !(m.Pos.File.Path == filepath.Clean(path) && from(m.Module)) {
				continue
			}
			for _, d := range m.Decls {
				if d.Kind == syntax.Import || d.Kind == syntax.Instance || d.Kind == syntax.Export {
					imported[d.Module] = true
				}
			}
			if !model && slices.ContainsFunc(m.Pos.File.Modules, func(m *syntax.Module) bool { return has(m, "invariant") || has(m, "observation") }) {
				continue
			}
			file, err := f.numbers.Of(m.Pos.File.Path)
			if err != nil {
				return err
			}
			used[file] = true
		}
		return nil
	}
	if len(f.specs) == 0 {
		return nil, nil
	}
	for _, d := range dirs {
		seen := map[*syntax.File]bool{}
		for _, m := range d.modules {
			file := d.home[m.Name]
			if seen[file] {
				continue
			}
			seen[file] = true
			model := func(m *syntax.Module) bool { return d.listed[m.Name] || d.reported[file.Path] }
			data := func(m *syntax.Module) bool { return d.data[m.Name] }
			if slices.ContainsFunc(file.Modules, model) {
				if err := use(file.Path, true, model); err != nil {
					return nil, err
				}
			}
			if slices.ContainsFunc(file.Modules, data) {
				if err := use(file.Path, false, data); err != nil {
					return nil, err
				}
			}
		}
	}
	for _, path := range f.specs {
		file, err := syntax.ParseFile(path)
		if err != nil {
			return nil, err
		}
		tests := func(m *syntax.Module) bool { return has(m, "run") }
		if slices.ContainsFunc(file.Modules, tests) {
			if err := use(path, false, tests); err != nil {
				return nil, err
			}
		}
	}
	for _, path := range f.specs {
		file, err := f.numbers.Of(path)
		if err != nil {
			return nil, err
		}
		if !used[file] {
			out = append(out, fmt.Sprintf("%s: no model of a list uses this file, and it has no tests", path))
		}
	}
	return out, nil
}

// strays returns a gap for each mutant below the directories DIR of the arguments DIR/... that is in a directory without a list. Without it, such a mutant would do nothing, and nobody would notice.
// unread are the mistakes in the syntax of the files there.
func (f *found) strays(dirs *directories) (out, unread []string, err error) {
	for _, path := range f.specs {
		n, err := f.numbers.Of(filepath.Dir(path))
		if err != nil {
			return nil, nil, err
		}
		if dirs.known[n] != nil {
			continue
		}
		file, err := syntax.ParseFile(path)
		if err != nil {
			// Without --run, unused says so, or a model that imports the file.
			unread = append(unread, err.Error())
			continue
		}
		ms, err := mutant.Read(file)
		if err != nil {
			return nil, nil, err
		}
		for _, m := range ms {
			out = append(out, gapOf(m, "its directory has no "+listName))
		}
	}
	return out, unread, nil
}

// has reports whether a module declares something with a qualifier.
func has(m *syntax.Module, qualifier string) bool {
	return slices.ContainsFunc(m.Decls, func(d *syntax.Decl) bool { return d.Kind == syntax.OpDef && d.Qualifier == qualifier })
}

// inOrder calls run for the numbers below n, as many at a time as there are processors, and yields what it returns in order. If full is true, the memory was not enough. Then inOrder calls it again
// while no other one runs, since they share the memory. shared says that this can still happen.
func inOrder[A any](n int, run func(i int, shared bool) (a A, full bool)) iter.Seq2[int, A] {
	return func(yield func(int, A) bool) {
		answers := make([]chan A, n)
		for i := range answers {
			answers[i] = make(chan A, 1)
		}
		var wg sync.WaitGroup
		defer wg.Wait()
		end := make(chan struct{})
		defer close(end)
		free := make(chan struct{}, runtime.GOMAXPROCS(0))
		var alone sync.RWMutex
		wg.Go(func() {
			for i := range n {
				select {
				case free <- struct{}{}:
				case <-end:
					return
				}
				wg.Go(func() {
					defer func() { <-free }()
					alone.RLock()
					a, full := run(i, n > 1)
					alone.RUnlock()
					if full && n > 1 {
						alone.Lock()
						a, _ = run(i, false)
						alone.Unlock()
					}
					answers[i] <- a
				})
			}
		})
		for i := range n {
			if !yield(i, <-answers[i]) {
				return
			}
		}
	}
}

// repository returns the directory with the .git that is nearest above a directory.
func repository(dir string) (string, error) {
	real, err := paths.Real(dir)
	if err != nil {
		return "", err
	}
	root, err := paths.Above(real, ".git")
	if err == nil && root == "" {
		err = fmt.Errorf("no directory above %s has a .git, so say with --root which one is the root of the repository", dir)
	}
	return root, err
}

// directories has the directories of lists. Several lists can share one.
type directories struct {
	numbers *paths.Numbers
	known   map[int]*directory
	order   []*directory
	// checked are the invariants and the temporal properties that a model must hold or keep, and broken those that a variant or a mutant must break. A list can do so for the definitions of another directory.
	checked, broken map[declared]bool
	// old are the lists that have mutants.
	old []string
	// asked are the temporal properties for which goint has looked whether something breaks them.
	asked map[declared]bool
}

// read reads a list.
func (ds *directories) read(path string) (*suite.Suite, error) {
	s, err := suite.Read(path)
	if err != nil {
		return nil, noFile(path, err)
	}
	if slices.ContainsFunc(s.Models, func(m suite.Model) bool { return len(m.Mutants) > 0 }) {
		ds.old = append(ds.old, path)
	}
	return s, nil
}

// warn says which lists must change before goint 0.5.0.
func (ds *directories) warn(w io.Writer) {
	for _, path := range ds.old {
		fmt.Fprintf(w, "[warning] %s: goint 0.5.0 will not read mutants from a list. Write them as comments in the specs: https://ymmt2005.github.io/goint/mutants.html#mutants-in-gointyaml\n", path)
	}
}

// declared is where a definition is: a file, and the offset in it.
type declared struct{ file, offset int }

func (ds *directories) declared(pos syntax.Pos) (declared, error) {
	n, err := ds.numbers.Of(pos.File.Path)
	return declared{n, pos.Offset}, err
}

// of returns the directory of a list.
func (ds *directories) of(list string) (*directory, error) {
	path := filepath.Dir(list)
	n, err := ds.numbers.Of(path)
	if err != nil {
		return nil, noFile(path, err)
	}
	d := ds.known[n]
	if d == nil {
		d = &directory{path: path, all: ds}
		if ds.known == nil {
			ds.known, ds.checked, ds.broken, ds.asked = map[int]*directory{}, map[declared]bool{}, map[declared]bool{}, map[declared]bool{}
		}
		ds.known[n] = d
		ds.order = append(ds.order, d)
	}
	return d, nil
}
