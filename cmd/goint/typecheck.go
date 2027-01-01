package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

const typecheckUsage = `goint typecheck FILE...

Looks for mistakes in the syntax, the names, the types and the effects of the files and of all that they import. It looks at
every definition, also at those that nothing uses, and evaluates none. So a file needs no init, step or value for a constant.
It also looks at the form of the mutants in comments. goint check looks at their names and types, too.

It prints nothing if there is no mistake. Otherwise, each mistake is a line on the standard error, which starts with its place:
FILE:LINE:COLUMN: [CODE] TEXT

The other commands do the same before they run something.

Exit codes:
  0  there is no mistake
  1  a file has a mistake. An import of a file that is not there is one, too
  2  there is no answer, since the arguments are wrong, or one of the files in them is not there

The exit codes and the form of a line stay the same in later versions. The text of a mistake can change.
`

func typecheck(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	files, err := parseFlags(flag.NewFlagSet("goint typecheck", flag.ContinueOnError), args, typecheckUsage, stdout)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err == nil && len(files) == 0 {
		err = errors.New("want at least one file")
	}
	if err != nil {
		fmt.Fprintf(stderr, "goint typecheck: %v\n", err)
		return exitNoAnswer
	}
	code := 0
	// Several files can import the same one.
	seen := map[string]bool{}
	for _, f := range files {
		if ctx.Err() != nil {
			fmt.Fprintln(stderr, "interrupted")
			return exitNoAnswer
		}
		p, err := resolve.Load(f)
		var inMutants syntax.Errors
		if err == nil {
			_, wrong := mutant.ReadAll(p)
			_ = errors.As(wrong, &inMutants)
			_, err = compile.Check(p)
		}
		var mistakes syntax.Errors
		if err != nil && !errors.As(err, &mistakes) {
			fmt.Fprintln(stderr, noFile(f, err))
			code = exitNoAnswer
			continue
		}
		mistakes = append(mistakes, inMutants...)
		for _, m := range mistakes {
			code = max(code, exitNo)
			if text := m.Error(); !seen[text] {
				seen[text] = true
				fmt.Fprintln(stderr, text)
			}
		}
	}
	return code
}
