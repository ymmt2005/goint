package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/itf"
)

// traceFiles is the flag --out-itf. Its text can have {seq} for the number of a trace, and {test} for the name of a test.
type traceFiles struct {
	pattern string
	// written has the files so far.
	written []string
}

func (f *traceFiles) flag(fs *flag.FlagSet, usage string) {
	fs.Func("out-itf", usage, func(s string) error {
		if s == "" {
			return errors.New("there is no name of a file")
		}
		f.pattern = s
		return nil
	})
}

// path returns the file for a trace. If the text has no {seq}, a number goes before the first dot of the name. The caller decides that by its flags and not by the result, so that a script knows the names, and an old file
// is not taken for a new one.
func (f *traceFiles) path(test string, seq int, numbered bool) string {
	// Windows allows no colon in the name of a file.
	p := strings.ReplaceAll(f.pattern, "{test}", strings.ReplaceAll(test, "::", "_"))
	n := strconv.Itoa(seq)
	if strings.Contains(p, "{seq}") {
		return strings.ReplaceAll(p, "{seq}", n)
	}
	if !numbered {
		return p
	}
	dir, name := filepath.Split(p)
	name, rest, dot := strings.Cut(name, ".")
	if dot {
		rest = "." + rest
	}
	return dir + name + n + rest
}

// write writes a trace, if there is the flag. The trace of a mistake before the first state has no states.
func (f *traceFiles) write(source, status, path string, t *check.Trace) error {
	if f.pattern == "" {
		return nil
	}
	b, err := itf.Marshal(filepath.ToSlash(source), status, t)
	if err != nil {
		return err
	}
	if err := os.WriteFile(path, b, 0o644); err != nil {
		return err
	}
	f.written = append(f.written, path)
	return nil
}

// say tells which files there are now.
func (f *traceFiles) say(w io.Writer) {
	switch n := len(f.written); {
	case f.pattern == "":
	case n == 0:
		fmt.Fprintf(w, "There is no trace, so --out-itf wrote nothing\n")
	case n == 1:
		fmt.Fprintf(w, "The trace is in %s\n", f.written[0])
	default:
		fmt.Fprintf(w, "The %d traces are in %s to %s\n", n, f.written[0], f.written[n-1])
	}
}
