// Command mutants-to-comments writes the mutants of a goint.yaml as comments into the specs:
//
//	go run github.com/ymmt2005/goint/cmd/mutants-to-comments@v0.4.0 [LIST...]
//
// LIST is a goint.yaml, or a directory with one. The default is the current directory.
//
// goint 0.5.0 reads mutants only from comments. The program changes the specs in place, so commit them before. It makes sure that each mutant is the same change as in the list, and says which ones it
// cannot convert. It does not change the list: goint check names each mutant that is still there, too. It is not a part of the goint command, so that goint needs no knowledge of old lists later.
package main

import (
	"flag"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
)

func main() {
	flag.Usage = func() {
		fmt.Fprintln(flag.CommandLine.Output(), "mutants-to-comments [LIST...]\n\nWrites the mutants of a goint.yaml as comments into the specs. It changes the specs in place, so commit them before.")
	}
	flag.Parse()
	lists := flag.Args()
	if len(lists) == 0 {
		lists = []string{"."}
	}
	os.Exit(run(lists, os.Stdout, os.Stderr))
}

// run converts lists. It returns 1 if a mutant has no comment, and 2 if there is a mistake in a list or a spec, or if it cannot write a file. A mistake changes nothing.
func run(lists []string, stdout, stderr io.Writer) int {
	fail := func(err error) int {
		fmt.Fprintf(stderr, "mutants-to-comments: %v\n", err)
		return 2
	}
	// The models of all lists of a directory count, since goint must know which one a mutant means.
	var all files
	dirs := map[int]*directory{}
	var order []*directory
	for _, path := range lists {
		if info, err := os.Stat(path); err == nil && info.IsDir() {
			path = filepath.Join(path, "goint.yaml")
		}
		dir := filepath.Dir(path)
		n, err := all.Of(dir)
		if err != nil {
			return fail(err)
		}
		if dirs[n] == nil {
			if dirs[n], err = readDirectory(dir, &all); err != nil {
				return fail(err)
			}
			order = append(order, dirs[n])
		}
		if err := dirs[n].add(path); err != nil {
			return fail(err)
		}
	}
	var results []*result
	for _, d := range order {
		for _, l := range d.lists {
			results = append(results, d.convert(l))
		}
	}
	for _, n := range slices.Sorted(maps.Keys(all.specs)) {
		s := all.specs[n]
		if s.changed == s.source {
			continue
		}
		info, err := os.Stat(s.path)
		if err == nil {
			err = os.WriteFile(s.path, []byte(s.changed), info.Mode().Perm())
		}
		if err != nil {
			return fail(fmt.Errorf("not all is converted: %w", err))
		}
	}
	code, converted := 0, 0
	for _, r := range results {
		fmt.Fprintf(stdout, "%s: %d converted, %d left\n", r.path, r.converted, len(r.left))
		for _, l := range r.left {
			fmt.Fprintf(stdout, "  left: %v\n", l)
			code = 1
		}
		converted += r.converted
	}
	if converted > 0 {
		fmt.Fprintln(stdout, "Now delete these mutants in the lists. goint check says which ones are still there.")
	}
	return code
}
