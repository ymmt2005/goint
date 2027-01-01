package main

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"iter"
	"os"
	"path/filepath"
	"strings"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/datafile"
	"github.com/ymmt2005/goint/internal/paths"
	"github.com/ymmt2005/goint/internal/suite"
)

const generateUsage = `goint generate [PATH...] [flags]

Writes the data that specs give to tests, for each entry of testdata in a goint.yaml. PATH is a directory with
such a file, or a file like it with another name. DIR/... stands for every goint.yaml below a directory, as for
goint check. The default is the current directory.

  - The cases of a module are the value of its definition cases: inputs with their answers. A set, a list or a map
    of them must not be empty.
  - Its histories are runs with the state after each step. They start with init and go on with step, or
    with historyInit and historyStep, and have each pair of facts about a state and a step. Comments with
    //goint:refuses and //goint:answer add what the code must refuse and answer. If the pairs need too many
    steps, some are missing. For a module that is too large, they are random runs. goint warns of both.

https://ymmt2005.github.io/goint/data-files.html describes the files, for tests in any language. They are the same on every system,
unless goint uses random runs since the memory was not enough. The key maxStates avoids that.

Exit codes:
  0  every file is written, or up to date with -check
  1  one is not. This includes a mistake in a spec, an invariant that is false, and a limit that leaves
     no data. If there is less data because of a limit, that is only a warning
  2  there is no answer, since the arguments are wrong, goint cannot read or write a file, or there is nothing
     to write

Flags:
`

// dataJob is one entry of the testdata in a goint.yaml.
type dataJob struct {
	datafile.Options
	// out is the path in the list, from the directory root, and path is the one to write.
	root, out, path string
	// err is why it cannot run.
	err error
}

type dataAnswer struct {
	data *datafile.Data
	err  error
}

func generate(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fail := func(err error) int {
		fmt.Fprintf(stderr, "goint generate: %v\n", err)
		return exitNoAnswer
	}
	var common verification
	fs := flag.NewFlagSet("goint generate", flag.ContinueOnError)
	checkOnly := fs.Bool("check", false, "write nothing, and only say whether the files are up to date")
	root := fs.String("root", "", "the `directory` that the paths in the lists start from. The default is the nearest one above each list with a .git")
	limits(fs, &common)
	args, err := parseFlags(fs, args, generateUsage, stdout)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		return fail(err)
	}
	if len(args) == 0 {
		args = []string{"."}
	}
	if *root != "" {
		// Otherwise, a misspelled one would become a new directory.
		if info, err := os.Stat(*root); err != nil || !info.IsDir() {
			return fail(fmt.Errorf("there is no directory %s for --root", *root))
		}
	}
	var numbers paths.Numbers
	found, err := findLists(args, &numbers)
	if err != nil {
		return fail(err)
	}

	var jobs []*dataJob
	dirs := directories{numbers: &numbers}
	for _, list := range found.lists {
		js, err := dataJobs(list, *root, &dirs)
		if err != nil {
			return fail(err)
		}
		jobs = append(jobs, js...)
	}
	// Windows and macOS have one file for two names that differ only in the case of letters.
	type output struct {
		root int
		out  string
	}
	modules := map[output]string{}
	for _, j := range jobs {
		root, err := numbers.Of(j.root)
		if err != nil {
			return fail(err)
		}
		to := output{root, strings.ToLower(j.out)}
		if other, ok := modules[to]; ok {
			return fail(fmt.Errorf("the modules %s and %s both write %s", other, j.Module, j.out))
		}
		modules[to] = j.Module
	}
	if len(jobs) == 0 {
		return fail(errors.New("no list has testdata"))
	}

	heap, end := limitMemory(common.maxMemory)
	defer end()
	failed := 0
	for i, a := range makeAll(ctx, jobs, common, heap) {
		if ctx.Err() != nil {
			return fail(errors.New("interrupted"))
		}
		j, err := jobs[i], a.err
		if err == nil {
			limit := ""
			if a.data.Limit != check.NoLimit {
				limit = j.limitText(common, a.data.Limit)
			}
			is, ok, putErr := put(j.path, a.data.JSON, *checkOnly, limit)
			if putErr != nil {
				return fail(putErr)
			}
			if ok {
				size := ""
				if n := len(a.data.JSON) / 1_000_000; n > 0 {
					// Somebody may not want such a file in a repository.
					size = fmt.Sprintf("%d MB, ", n)
				}
				fmt.Fprintf(stdout, "[ok] %s: %s, %s%s\n", j.out, a.data.Summary, size, is)
				if w := a.data.Warning; w != "" {
					switch {
					case a.data.Limit == check.NoLimit:
						// goint did choose from all steps.
					case j.MaxStates == 0:
						w += "\nSet maxStates of this entry in goint.yaml to a smaller number, such as 1000000, so that goint gets here sooner, and on every computer."
					case a.data.Limit == check.HeapLimit:
						w += "\nThe memory was not enough. With more of it, the histories can be others. A smaller maxStates makes them the same on every computer."
					}
					fmt.Fprintf(stdout, "  [warning] %s\n", strings.ReplaceAll(w, "\n", "\n  "))
				}
				if len(a.data.Unchecked) > 0 {
					fmt.Fprintf(stdout, notChecked, strings.Join(a.data.Unchecked, ", "))
				}
				for _, note := range a.data.Notes {
					fmt.Fprintf(stdout, "  %s\n", note)
				}
				continue
			}
			err = errors.New(is)
		}
		failed++
		first, rest, _ := strings.Cut(strings.TrimSpace(err.Error()), "\n")
		if rest != "" {
			// It is a report, such as a trace.
			first, rest = "there is no data", err.Error()
		}
		fmt.Fprintf(stdout, "[failure] %s: %s\n", j.out, first)
		indent(stdout, rest)
	}
	if failed > 0 {
		return exitNo
	}
	return 0
}

// makeAll makes the data of all jobs, in order. A job for which the memory was not enough gets a second try.
func makeAll(ctx context.Context, jobs []*dataJob, common verification, heap uint64) iter.Seq2[int, dataAnswer] {
	return inOrder(len(jobs), func(i int, shared bool) (dataAnswer, bool) {
		j := jobs[i]
		if j.err != nil {
			return dataAnswer{err: j.err}, false
		}
		o := j.Options
		o.MaxStates, o.MaxHeap, o.SharedHeap = cmp.Or(o.MaxStates, common.maxStates), heap, shared
		d, err := datafile.Make(ctx, o)
		full := false
		if l := (*datafile.LimitError)(nil); errors.As(err, &l) {
			full = l.Limit == check.HeapLimit
			err = fmt.Errorf("goint stopped at %s, so there is no data", j.limitText(common, l.Limit))
		}
		return dataAnswer{d, err}, full
	})
}

// limitText says what the search for a job stopped at.
func (j *dataJob) limitText(common verification, l check.Limit) string {
	if l == check.StatesLimit && j.MaxStates != 0 {
		return fmt.Sprintf("maxStates: %d", j.MaxStates)
	}
	return common.limitText(l)
}

// dataJobs returns the jobs of a list.
func dataJobs(list, root string, dirs *directories) ([]*dataJob, error) {
	s, err := suite.Read(list)
	if err != nil {
		return nil, noFile(list, err)
	}
	if len(s.Testdata) == 0 {
		return nil, nil
	}
	d, err := dirs.of(list)
	if err != nil {
		return nil, err
	}
	// A mistake in one of the specs could hide a module, so nothing here has data. Other lists can.
	wrong := d.read()
	if file := (*fs.PathError)(nil); errors.As(wrong, &file) {
		return nil, wrong
	}
	if root == "" {
		if root, err = repository(d.path); err != nil {
			return nil, err
		}
	}
	var jobs []*dataJob
	for _, t := range s.Testdata {
		j := &dataJob{root: root, out: t.Out, path: filepath.Join(root, filepath.FromSlash(t.Out))}
		j.Module, j.Histories, j.Read, j.MaxStepsKey = t.Module, t.Histories, os.ReadFile, "maxSteps"
		j.MaxSteps, j.MaxStates, j.Sample, j.Partial = t.MaxSteps, t.MaxStates, true, true
		if f := d.home[t.Module]; wrong != nil {
			j.err = wrong
		} else if f == nil {
			j.err = d.noModule(t.Module)
		} else {
			j.File = f.Path
		}
		if t.Program != nil {
			j.err = errors.New("the list has a program for it, and goint runs none. Take the key program away, and let the test read the file as it is")
		}
		jobs = append(jobs, j)
	}
	return jobs, nil
}

// put writes a file, or only compares it. It says what the file is now, and whether that is right. limit is what the search stopped at, if the data are random runs.
func put(path string, data []byte, checkOnly bool, limit string) (is string, ok bool, err error) {
	old, err := os.ReadFile(path)
	missing := errors.Is(err, fs.ErrNotExist)
	switch {
	case err == nil && bytes.Equal(old, data), err == nil && bytes.Contains(old, []byte("\r\n")) && bytes.Equal(bytes.ReplaceAll(old, []byte("\r\n"), []byte("\n")), data):
		// Git can write the line ends of Windows there.
		return "up to date", true, nil
	case err != nil && !missing:
		return "", false, err
	case checkOnly && missing:
		return "the file is not there. Run goint generate", false, nil
	case checkOnly && limit != "":
		// Another computer can have more memory, and another command another limit.
		return fmt.Sprintf("not up to date. goint stopped at %s, and compared random runs. If it did not stop there for the file, take a larger limit. Otherwise, the spec has changed, or another version of goint wrote it, so run goint generate", limit), false, nil
	case checkOnly:
		return "not up to date. The spec has changed, or another version of goint wrote it. Run goint generate", false, nil
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o777); err != nil {
		return "", false, err
	}
	return "written", true, os.WriteFile(path, data, 0o666)
}
