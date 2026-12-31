# Commands

These are the texts that `goint COMMAND --help` prints.
Flags can stand before or after the files, with one dash or two, as `--main=small` or `--main small`.
After `--`, everything is a file, also `-shop.qnt`.

The words in brackets, such as `[ok]`, and the exit codes stay the same in later versions.

## Exit codes

A script can rely on these:

| Command | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| `check` | All is as it must be | Something is not | No answer | |
| `verify` | The rules hold | A rule is broken | No answer | Stopped at a limit |
| `run` | Found nothing | A rule is broken | No answer | |
| `test` | All tests pass | A test fails | No answer | |
| `typecheck` | No mistake | A mistake in a spec | No answer | |
| `generate` | All files are written, or up to date with `-check` | One is not | No answer | |

"No answer" is for wrong arguments and missing files, and also for these:

- **`verify` and `run`:** a mistake in the spec. For `verify`, a temporal property that is too large, too.
  So a script that expects a violation does not take a typing mistake for one.
- **`test`:** a mistake that goint finds before it runs a test, such as a wrong name or type.
  A test fails if it cannot run since a constant has no value, or if it runs into a mistake, such as a division by zero.
- **`check`:** a mistake in a `goint.yaml`, in the syntax of a spec next to it, or in the form of a mutant in one.
  With `DIR/...`, also in the form of a mutant in any other directory there, and in the syntax of a file that no list uses.

`check` gives 1 for all other mistakes: the syntax of a file that a spec of the list imports from another directory, a wrong name or type, a mistake that shows in a state, and a temporal property that is too large.

## goint check

Checks all that a [`goint.yaml`](goint-yaml.md) lists. See [Checking a project](project.md).

<!-- in . -->
```console
$ goint check --help
goint check [PATH...] [flags]

Checks what a goint.yaml lists. PATH is a directory with such a file, or a file like it with another name.
DIR/... stands for every goint.yaml below a directory, but for those in directories with the name vendor or
node_modules or with one that starts with . or _, and those in other Git repositories. The default is the
current directory. The .qnt files of the same directory have the modules.

  - A model must hold: every invariant is true in every state, and some state reaches each observation. This
    leaves out those that an import hides or gives a prefix. goint names such invariants. The temporal
    properties that the list names must hold, too.
  - A variant of a model must break some of these properties, and may have to keep others.
  - A mutant is a model with a small change, which a comment with //goint:mutant in a spec describes. It must
    break a property, or else the model does not check the changed rule at all. Some model of the list must
    check each mutant.
  - Something must break each invariant, since it could be true for no good reason otherwise. And some model
    must check it. Something must also break each temporal property that must hold.
  - The list must have each module with an init, a step, and something to check, unless a model of the list
    imports it. A module in testdata does not have to be a model, too.
  - With DIR/..., each .qnt file below must have a module that a list has or that a listed one imports. A file
    with tests for goint test is fine, too. A module in testdata or a file with tests does not count for what it
    imports, if that has invariants or observations: a model must check them.

goint.schema.json describes the file.

Exit codes:
  0  everything came out as it must
  1  something did not. This includes a wrong name or type in a spec, and a module, a name or a text in
     the list that no spec has
  2  there is no answer, since the arguments are wrong, goint cannot read the list, a spec next to it or a
     mutant in one, or there is nothing to check

Flags:
  -max-memory gigabytes
    	stop when goint uses about so many gigabytes. 0 stands for no limit. A single expression that builds a huge set can need more (default 4, or GOMEMLIMIT if that is less)
  -max-states states
    	stop after so many states. 0 stands for no limit (default 100000000)
  -run regexp
    	check only what has a match of this regexp in its line of the output. What the list lacks is left out then, except for a mutant that nothing checks. A mutant shows something only if its model holds, so check that, too
```

## goint generate

Writes test data. See [Tests in other languages](other-languages.md).

<!-- in . -->
```console
$ goint generate --help
goint generate [PATH...] [flags]

Writes the data that specs give to tests, for each entry of testdata in a goint.yaml. PATH is a directory with
such a file, or a file like it with another name. DIR/... stands for every goint.yaml below a directory, as for
goint check. The default is the current directory.

  - The cases of a module are the value of its definition cases: inputs with their answers. A set, a list or a map
    of them must not be empty.
  - Its histories are runs with the state after each step. They start with init and go on with step, or
    with historyInit and historyStep, and have each pair of facts about a state and a step. Comments with
    //goint:refuses and //goint:answer add what the code must refuse and answer. If the pairs need too many
    steps, some are missing. For a module that is too large, they are random runs. goint warns of both. With a variable kind,
    they have each value that it can get.

https://ymmt2005.github.io/goint/data-files.html describes the files, for tests in any language. They are the same on every system,
unless goint uses random runs since the memory was not enough. The key maxStates avoids that.

Exit codes:
  0  every file is written, or up to date with -check
  1  one is not. This includes a mistake in a spec, an invariant that is false, and a limit that leaves
     no data. If there is less data because of a limit, that is only a warning
  2  there is no answer, since the arguments are wrong, goint cannot read or write a file, or there is nothing
     to write

Flags:
  -check
    	write nothing, and only say whether the files are up to date
  -max-memory gigabytes
    	stop when goint uses about so many gigabytes. 0 stands for no limit. A single expression that builds a huge set can need more (default 4, or GOMEMLIMIT if that is less)
  -max-states states
    	stop after so many states. 0 stands for no limit (default 100000000)
  -root directory
    	the directory that the paths in the lists start from. The default is the nearest one above each list with a .git
```

## goint verify

Visits every state. See [Checking every state](verify.md).

<!-- in . -->
```console
$ goint verify --help
goint verify FILE [flags]

Checks the invariants of a module in every state that it can reach. Without --invariant, these are
the definitions of the module that start with "invariant", with those that it imports without a
prefix. A module in between has to export them. goint also says which of its observations no state reaches.
With --temporal, it also checks temporal properties, such as "every request gets an answer at some time".

The flags have the meaning that they have for quint verify --backend=tlc, but for --max-steps,
which TLC ignores.

Exit codes:
  0  every invariant holds in every state, and every --temporal property for every behavior. Or an --observation is
     reached. The search ends there, so an invariant may still be false in a later state, and goint does not check the
     temporal properties
  1  an invariant or a --temporal property is false, or no state reaches an --observation
  2  there is no answer, since the arguments or the spec have a mistake, since a temporal property is too large, or
     since there is nothing to check
  3  the search stopped at a limit, and found nothing before

The exit code and the word in brackets, such as [ok], stay the same in later versions. The rest of the output
can change.

Flags:
  -backend tlc
    	goint has only one, which takes the place of tlc
  -init action
    	the initial action (default "init")
  -invariant expressions
    	expressions that must be true in every state, separated by commas
  -invariants expressions
    	the same expressions, separated by spaces: --invariants a b c
  -main module
    	the module to check (default: the only one, or the one with the name of the file)
  -max-memory gigabytes
    	stop when goint uses about so many gigabytes. 0 stands for no limit. A single expression that builds a huge set can need more (default 4, or GOMEMLIMIT if that is less)
  -max-states states
    	stop after so many states. 0 stands for no limit (default 100000000)
  -max-steps steps
    	look only at states after at most so many steps (default: no limit)
  -no-invariant
    	check no invariant
  -observation expression
    	stop at the first state in which this expression is true, and fail if there is none
  -out-itf file
    	write the trace of a violation or an --observation to this file, in the Informal Trace Format. Several traces have the numbers 0, 1 and so on, for which {seq} in the name stands. Without it, the first one gets this name, and the others have their number in it
  -search-observations
    	goint always does this. The flag is there for Quint's sake (default true)
  -step action
    	the action of a step (default "step")
  -temporal expressions
    	temporal properties that must hold, as expressions separated by commas. goint checks no others, since many definitions with this name are only assumptions
```

## goint run

Goes random ways through the states. See [Random runs](run-and-test.md#random-runs).

<!-- in . -->
```console
$ goint run --help
goint run FILE [flags]

Goes random ways through the states of a module, and checks its invariants there. It never sees all states, so it can miss a violation.
goint verify sees them all, if there are not too many. The invariants and observations are those that goint verify checks.

The flags have the meaning that they have for quint run. The same --seed gives other choices than in Quint.

Exit codes:
  0  no violation found, or an --observation is reached
  1  an invariant is false, or no sample reaches an --observation
  2  there is no answer, since the arguments or the spec have a mistake, or since there is nothing to check

The exit code and the word in brackets, such as [ok], stay the same in later versions. The rest of the output
can change.

Flags:
  -backend rust
    	goint has only one, which takes the place of rust and typescript
  -init action
    	the initial action (default "init")
  -invariant expressions
    	expressions that must be true in every state, separated by commas
  -invariants expressions
    	the same expressions, separated by spaces: --invariants a b c
  -main module
    	the module to check (default: the only one, or the one with the name of the file)
  -max-samples many
    	how many samples to take. Each is one random way (default 10000, or 1 with --seed)
  -max-steps steps
    	how many steps a sample has at most (default 20)
  -n-traces many
    	write many traces with --out-itf, those of the longest samples. A violation or an --observation has only one, with the number 0 (default 1)
  -no-invariant
    	check no invariant
  -observation expression
    	stop at the first sample in which this expression becomes true, and fail if there is none
  -out-itf file
    	write the trace to this file, in the Informal Trace Format. {seq} in the name stands for the number of the trace. If there is no violation and no --observation is reached, it is that of the longest sample
  -seed number
    	a number that decides all random choices, to repeat a result
  -step action
    	the action of a step (default "step")
```

## goint test

Runs the tests in a spec. See [Tests in a spec](run-and-test.md#tests-in-a-spec).

<!-- in . -->
```console
$ goint test --help
goint test FILE [flags]

Runs the tests of a module. These are its definitions with a name that ends with "Test", with those that it imports. If a test makes
random choices, it runs many times, each time with others.

The flags have the meaning that they have for quint test. The same --seed gives other choices than in Quint.

Exit codes:
  0  every test passed
  1  a test failed, or cannot run, such as when a constant has no value
  2  there is no answer, since the arguments have a mistake, since the spec has one that goint finds before it runs
     a test, such as a wrong name or type, or since there is no test

Flags:
  -backend rust
    	goint has only one, which takes the place of rust and typescript
  -main module
    	the module to test (default: the only one, or the one with the name of the file)
  -match expression
    	run the definitions whose name matches this regular expression (default Test$)
  -max-samples often
    	how often a test with random choices runs (default 10000, or 1 with --seed)
  -out-itf file
    	write a trace of each test to this file, in the Informal Trace Format. {test} in the name stands for the name of the test, and {seq} for its number. If a test passes, it is the trace of the first sample
  -seed number
    	a number that decides all random choices, to repeat a result
```

## goint typecheck

Looks for mistakes, and runs nothing. See [Before each commit](ci.md#before-each-commit).

<!-- in . -->
```console
$ goint typecheck --help
goint typecheck FILE...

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
```

## goint --version

Prints the version.
