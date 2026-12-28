# goint: Quint for Go, in Go

Status: milestones 0 to 7 and 9 are built. Open are the measurement of milestone 0 in CI, the use in a real CI job of milestone 3, and a run of the ported tests of milestone 5 on the real code.

goint follows the latest release of Quint, which is 0.35.1 now.

## Goal

Check Quint specs, and test Go code against them, with nothing but the Go toolchain.
No Node.js, no JVM, no downloaded binaries, no cgo.

goint reads the **same `.qnt` files** as Quint. It is another implementation, not another language.
So the official tools stay usable: the editor plugins, Apalache for symbolic checks, and `quint` itself as the
oracle that goint is tested against.

### What replaces what

| Today | Written in | In goint |
|---|---|---|
| `quint` parser, type checker, effect checker | TypeScript | Rewritten in Go |
| `quint run`, `quint test` | TypeScript, Rust | Rewritten in Go, on the same evaluator as the checker |
| Apalache as the translator from Quint to TLA+ | Scala | **Not needed.** The checker runs Quint directly |
| TLC | Java | Rewritten in Go: explicit-state search |
| quint-connect | Rust | A Go package for `go test` |
| Apalache as a symbolic model checker | Scala + Z3 | **Not replaced.** See [Non-goals](#non-goals) |

## Why it is worth doing

Measured on a 16-core machine with Quint 0.35.1 and the TLC backend:

| | Time |
|---|---|
| `quint verify` of a model with **5 states** | 3.1 s |
| of which: translating Quint to TLA+ through Apalache (`quint compile --target=tlaplus`) | 2.7 s |

Almost all of the time is startup and translation, and not search.
In a real suite of 63 checks (models and mutants, 170,000 distinct states in total), 45 checks have fewer than 1,000 states.
The suite takes 2 min 26 s in CI with parallel jobs, after the tools are installed.

An in-process checker removes that cost. This also changes how specs can be used:
a check, a mutant or a replay becomes an ordinary Go test.

It also removes workarounds that a Go project needs today: parsing TLA+ values out of a DOT dump of the state graph,
mapping mangled variable names back, choosing free ports, and searching log text for "is violated".

## Non-goals

- **Symbolic checking and proofs** (Apalache, Veil, Lean). These need an SMT solver. The mature ones are C++, and I found no
  pure Go solver that covers what Apalache needs. Writing one is a larger project than all of goint. Because the language is
  the same, a user can still run `quint verify --backend=apalache` on the same file.
- **TLA+ input or output.** goint has no need for TLA+.
- **Reproducing Quint's random traces for a given seed.** Seeds are reproducible within goint only.
- **An editor plugin.** The existing ones work on the same files.

## Prior art in Go

| Project | What it does | Why it is not enough |
|---|---|---|
| [quint-connect-go](https://github.com/senna-lang/quint-connect-go) | Replays ITF traces in `go test` | Runs the `quint` CLI to get traces |
| [kripke](https://github.com/matejch/kripke), [diexodos](https://github.com/haru0017/diexodos) | Explicit-state checkers | Models are Go code, not Quint. Useful as references for search and liveness |

## Architecture

```
 .qnt ──► syntax ──► resolve ──► types ──► lower (effects) ──► core
                                                        │
                                                        ▼
                                              exec (closures over values)
                                            ┌───────────┼───────────┐
                                            ▼           ▼           ▼
                                          check        sim       reference
                                     (all states)   (random)   (only for tests)
                                       │         │      │
                                       ▼         └──┬───┘
                                   datafile ──►     ▼
                                       │        cmd/goint
                                       ▼
                                 mbt (go test)
```

| Package | Content |
|---|---|
| `internal/syntax` | Lexer, parser, AST with positions |
| `internal/resolve` | Files, modules, imports, instances, names |
| `internal/types` | Type inference: polymorphism, row types for records, sum types |
| `internal/lower` | Which variables a definition reads and updates; the modes `pure`, `def`, `action`, `temporal`. Translates the checked source to `core` at the same time |
| `internal/core` | The program that runs. It has values and actions, but no operators as values |
| `internal/compile` | From a module to its program, with all checks |
| `internal/value` | Immutable values with canonical form, order and hash |
| `internal/builtin` | The built-in operators for values |
| `internal/exec` | Compiles `core` to Go closures, for a search and for a run |
| `internal/reference` | A slow and simple evaluator of the source, which says what a spec means. Only tests use it |
| `internal/check` | State search, invariants, observations, counterexamples, state graph, the value of a definition |
| `internal/sim` | Random runs, and `run` tests |
| `internal/datafile` | The data for tests: cases, the choice of histories, and their JSON |
| `internal/suite` | Reads `goint.yaml`. `goint.schema.json` describes the format for editors, and a test compares the two |
| `internal/paths` | Which file or directory a path stands for, by asking the system |
| `internal/itf` | Traces in the Informal Trace Format, for other tools |
| `internal/report` | Values, and traces with what each step changed, for people to read |
| `cmd/goint` | Command line |
| `mbt` | The only public package: cases and histories in Go tests |

`mbt` has only what a test needs. Everything else stays internal until somebody needs it.

### Design decisions

**1. A hand-written parser, not ANTLR.**
Upstream's grammar has TypeScript actions in it, so it cannot be reused as it is, and ANTLR adds a runtime dependency.
The grammar is small (about 100 lines of expression rules). A hand-written one gives better error messages.
The risk is a subtle difference in precedence, such as `and` over `or` over `iff` over `implies`. Comparing the AST with
`quint parse --out` on a corpus covers that.

**2. Interpret the spec directly.**
There is no TLA+ in between, so names, types and source positions survive into every error and trace.

**3. An action is a generator of next states.**
Compile an action to a function that calls a continuation for each way to take it:

- `x' = e` writes a slot of the next state, and undoes it on return.
- `all` chains its parts. `any` tries each part.
- `nondet x = S.oneOf()` tries each element. An empty set gives no step.
- A guard that is false gives no step.

This handles actions passed as arguments, and actions inside `if` and `match`. The names of actions and the `nondet`
picks in a trace come from running its steps again (see milestone 1). The simulator has a small compiler of its own for actions, since a run takes one
way and must not go back. Both share the values.

**4. Values are canonical.**
A set has one representation whatever built it, so `1.to(3) == Set(1, 2, 3)` holds and states can be compared.
Intervals, power sets, tuples of sets and sets of maps stay lazy until something needs their elements.
Integers use `int64` and move to `big.Int` on overflow. TLC stops at 32 bits.

**5. The search is exact and deterministic.**
Breadth-first, level by level, on all cores. States are compared in full and not only by a 64-bit fingerprint, so no state is
lost to a collision. The search numbers the different values of each variable, and a state is a row of these numbers. This is exact,
and takes a fraction of the memory of the values. The rows are sorted, in tries of 256 (see milestone 9), so a state takes about 3 bytes. There is no
index: the new states of a level are sorted, and compared with the older ones in one pass. A variable can have about four billion different values. The
same spec always gives the same counts, and the same shortest counterexample, however many cores run it, unless a limit on states or memory ends the search (or a mistake, see "What it costs" in milestone 9). A fingerprint mode for even larger models can
come later, and must print the risk.

**6. Do not repeat work.**
The step is split at its `any` into branches, and goint finds out which variables each branch depends on.
If two states agree on these variables, a branch runs for only one of them.
Many specs have variables that only record something for an invariant, so this saves most of the work in some models.
For this, goint keeps the combinations of values on which the branches ran, in tries like those of the states, once for all branches that depend on the
same variables. This takes about 3 bytes for each combination. Some of them save nearly nothing, but goint keeps them, since whether they
will help shows only later.
Results of pure definitions are also kept for a while, by their arguments.
Neither changes a result, and tests compare with both turned off.
A mistake in finding out what a branch reads would hide states, and so violations. So every run of a branch also records what it
really reads, and goint stops with an internal error if the analysis missed something.

**7. Strict where Quint is silent.**
goint reports what would make a check pass without checking anything:

- an invariant that an import hides or gives a prefix, so that nobody checks it
- an invariant that no mutant or variant breaks (in `goint check`)
- an `observation` that is never reached
- a search that stopped at a limit. It is "incomplete", and never "ok"

**8. No external process and few dependencies.**
The core uses only the standard library. `goint check` reads its `goint.yaml` with `github.com/goccy/go-yaml`, which has no dependencies itself.

**9. The same on Linux, Windows and macOS.**
goint uses only what the standard library has on all three, and has the same defaults on each. The CI of this repository runs the tests on
Linux and Windows. For macOS, it only checks that everything compiles, since GitHub's runners for it are too often not available. Only the programs that record results from Quint may need Unix.

## Testing code against a spec

quint-connect replays random runs, which rarely reach deep situations. goint can visit all states, so it chooses the runs by what they cover.

| Kind | What the spec gives | What the test does |
|---|---|---|
| **Cases** | Inputs with their answers | Asks the real code for each |
| **Histories** | Runs that together have every value of the variable `kind` | Makes each step happen, and compares the state after every step |

[manual/src/data-files.md](manual/src/data-files.md) has the rules and the format, and [examples/login](examples/login) an example.

    spec -> check.Visit (all states and steps) -> histories -> JSON -> file (goint generate) -> any language
                                                                 \-> mbt, in memory    <- file

There is one path: `mbt` reads the same JSON, whether it comes from a file or from a spec. So the format has one writer and one reference reader.

Decisions:

- **The format is stable**, and a file has its version. Which histories a file has may change with a new version of goint.
- **The author of a spec does not think about the file.** `cases` says what the cases are, in the form that is natural for the spec. Any compaction would be goint's job. There is none:
  the largest table of the corpus has 2.6 MB, and 37 KB compressed. With each repeated value written once, under a key made from its content, it had 0.6 MB, but 53 KB compressed. Each reader would have
  to resolve these keys, and nobody could read a change. A compact form can come as version 2, without a change of any spec.
- **A spec in the Go module of the test needs no file.** `go test` does not notice a changed file outside of the module (`cmd/go/internal/test/test.go`, "Do not recheck files outside the module"), and would show
  an old pass. So `mbt` refuses such a file, for a spec and for data, and `goint generate` writes one into `testdata/`, with `-check` for CI. A symbolic link would satisfy the cache, but not a CI job that chooses its tests
  by the changed files, and not Git on Windows.
- **A test cannot overlook a change of the spec.** What the data has and the Go type has not is an error, and so is a field that gets nothing from the data, unless its tag says that this is right (`omitzero`).
- **A test cannot test nothing.** A set, a list and a map outside of a case are tables, and no table may be empty. manual/src/data-files.md has this rule, and goint refuses to write such data. A reader cannot know
  it all, since a map and a record look the same in JSON.
- **goint does not copy the rules of others.** Which field of a struct gets a key is up to the JSON package. So `mbt` lets it write the decoded value again, and compares the keys. Which files `go test` looks at
  is up to the go command. So `mbt` takes only paths for which there is no doubt. Which names a system can have, and which are one file, is up to the system. So an `out` has only characters that all
  systems treat alike, and `internal/paths` asks the system whether two files are the same. Before, goint had its own versions of these rules, and most of the bugs in the reviews of this milestone.
- **`goint generate` only writes and compares the files of the lists.** It does not look for files that no list has any more. For this, goint would have to see the whole repository, and know which files are its
  own. The mistake is easy to see in a pull request.
- **Each command checks its own part of a list.** `goint generate` checks `testdata`, and `goint check` checks `models`. A module in `testdata` does not have to be a model, since it often has an instance of a design with
  small constants. But what it imports needs a model.
- **What does no harm in normal use is a limitation in the documents**, and no code: manual/src/data-files.md and the package `mbt` list them.
- **One place keeps to the limits.** All text of a data file goes through one writer, which looks at the memory, the length and the context. So no kind of data gets around them.
- **goint runs no other programs.** The list of another tool can have a `program` that shapes the data. `goint generate` refuses this key, and `goint check` ignores it.

Left out, and why:

- **`goint gen`**, for Go types from a spec. In real tests, these are 20 lines, and they group the variables by what the test does with them. A generator cannot know that. A mistake in them is an error at once.
- **A scheduler to hold code between two steps.** In the only example, it is one piece with the client of a database. What is left without that is a pair of channels.
- **Random runs**, for models that are too large to visit. There is no example yet.
- **The names of steps from goint**, in place of a variable such as `did`. goint knows the actions and the picks of a step, but half of the real tests need more, such as what the code had read before.

## Command line

| Command | Does |
|---|---|
| `goint check` | Checks models, variants and mutants, as a `goint.yaml` beside the specs lists them |
| `goint verify FILE` | Checks one module, with the flags of `quint verify` that say what to check |
| `goint run`, `goint test` | Simulates, and runs `run` tests |
| `goint typecheck FILE...` | Looks for mistakes in syntax, names, types and effects, and runs nothing |
| `goint generate [-check]` | Writes the cases and histories for tests |

`check` and `generate` take `DIR/...` for every `goint.yaml` below a directory. `check` then also reports a `.qnt` file that nothing uses, and one with invariants that only
`testdata` or tests import.

Mutants are part of the tool: a mutant replaces one piece of text in a spec, and names the invariant that must break.
They are cheap once a check has no startup cost.

## Milestones

The order puts the largest risk first. Each milestone ends with something that can be measured.

### 0. Prove the checker on Quint's own IR

`quint compile --target=json` prints a flat module with types. I tried it on a spec with 17 variables:
it works, takes 3 s, and that program uses only 37 built-in operators.
So the checker can be built and judged before goint has a parser.

- `value`, `eval` with the operators that the corpus uses, and a parallel `check`.
- **Done when**, on a private corpus of two suites of real specs (the one measured above, and a larger one with 88 mutants):
  - every model has the same number of distinct states as with TLC, and every variant and mutant breaks the same invariant;
  - the 63 checks of the first suite together take **less than 10 s** in CI, without the time of `quint compile`.
- **If it fails:** stop, and reconsider. If it is only the speed, compare interning of values and compiling specs to Go code
  before going on.

Results so far, on 16 cores:

| | TLC through `quint verify` | goint |
|---|---|---|
| First suite, 63 checks | 2 min 26 s (CI, parallel jobs) | 2.3 s |
| The same, limited to 4 cores | | 2.8 s |
| Second suite, 122 checks | | about 15 s |
| Its largest model, about 940,000 states | 119 s | 2 to 3 s |

All checks give the expected result, and the state counts equal those of TLC in all 20 models that have one.
The run in CI is still to be done.

The corpus runs with `GOINT_CORPUS=dir go test -count=1 ./internal/check`, which describes the format of the directory. This test sets the garbage
collector to 400%. `check.Run` leaves that to its caller, so a program with the default of 100% is slower.
The second suite needs up to 2 GB of memory.

The JSON reader was a test helper until the design of [One meaning for a spec](#one-meaning-for-a-spec). Now `internal/reference` tells a bug in the front end from a bug in the evaluator.

### 1. Parsing and names

- `syntax`, `resolve` with imports from files and instances, and `ir` with positions in the source.
- Errors and counterexamples show positions, the names of actions, and the values that `nondet` picked.
- **Done when** goint reads the `.qnt` files of the corpus and gives the same results as from Quint's IR, the AST matches Quint's on the
  upstream examples, and the upstream fixtures with errors of syntax and names are refused, with the same codes where a code exists.

Done. The evaluator read the shape of Quint's JSON until the design of [One meaning for a spec](#one-meaning-for-a-spec) gave goint its own form of the program.

The search notes nothing about what a step does. For a trace or an error, goint runs the steps in question again with a slower form of the
same closures, which notes each action, each pick and each place (`internal/exec/explain.go`). If a step can happen in more than one way,
goint shows the first one. Quint's `run --mbt` records similar data. A comparison by hand with its random traces found no difference. It is not in this repository yet.

A module that is imported as it is exists once, and an instance is a copy of the module and of what it imports. Quint breaks this rule in
some cases (`docs/quint-issues.md`, 8 to 12), and goint does not follow it there. If a name could come from two copies of a module, goint
refuses it, while Quint takes the last import.

goint is not released as a checker after this milestone. Without types, a mistake in a spec could make an invariant hold for no reason.

### 2. Types and effects

- `types`: inference as in Quint. Done. See `internal/types`.
- `effects`: "every variable is assigned exactly once in each branch", and the modes. Done. See `internal/lower`. The evaluator checks the first one
  itself while it runs, and this finds it before.
- **Done when** the inferred types match Quint's on the upstream examples and the corpus, and the upstream fixtures with errors of types
  and effects are refused, with the same codes where a code exists. `quint` is no longer needed at run time.

The type checker follows the rules of Quint, but not its algorithm: variables get their values in place, and a level says to which definition
each belongs. `internal/conformance/types.txt` has the cases, and `testdata/types.want.json` what Quint says about them. The tests list each
spec that the two judge in another way, with the reason. Most are mistakes in Quint (`docs/quint-issues.md`, 13 to 18). An error is at the
smallest part that it is about, often inside the call that Quint reports, and there is one for each definition.

The types of all expressions were also compared for the upstream specs and for some 60,000 random programs. The generator for these is not in this
repository yet.

The effect checker has the rules of Quint, but it does not unify anything. The effect of a definition has symbols for its parameters, and a call puts
the arguments in their place. "These branches update the same variables" stays a part of the definition as long as it has symbols, and each call
checks it.

So goint accepts some correct actions that Quint refuses, such as `action pick(a, b, c, d) = any { all { a, b }, all { c, d } }`, where Quint
says "Unification for unions of entities is not implemented". It refuses more only for a listed mistake. A spec that only goint accepts does not
work with Quint, which the documentation has to say.

`internal/conformance/effects.txt` has the cases. The suite also calls every built-in operator with arguments that read, update or are temporal, one
after the other, and compares what comes out. Some 15,000 random programs were compared as well. Where only goint accepted one, Quint was asked about the same program with all
calls written out, and it agreed. `TestExpandedCalls` in `internal/lower` does the same without Quint: a random spec with operators that take operators must
be refused if it is wrong with all calls written out.

### 3. The command line for daily use

- `verify`; `check` with models, variants, mutants and observations; readable counterexamples that mark what each step changed.
- `check` and `verify` say if no step was possible at all, such as with `--step="1 > 2"`. The invariants then hold for no good reason. Quint says `[ok]`.
- `README.md`, with the charts of a benchmark, and `benchmark/README.md` with its tables: goint against `quint verify --backend=tlc`. `go run ./benchmark` repeats it: time, CPU time and peak memory, summed
  over all processes that a command starts.
  - It uses public models whose number of states is known, such as two-phase commit, and fails if one side finds another number.
  - It also runs Java with a small heap, since Java takes the memory that it may, and Quint allows TLC 8 GB.
  - It says that this is about Quint with TLC. Apalache's own symbolic checking does something else, which goint does not replace.
  - On WSL, Quint waits 5 seconds if it does not find a server at its port, unless the port was just in use. The benchmark takes such a port, since
    other systems refuse the connection at once.
- What the README says about correctness must be something a reader can check: goint gives the same results as Quint and TLC on the whole
  conformance suite, and where it differs on purpose, `docs/differences.md` lists the difference with a spec that reproduces it. A test fails if
  a case is missing there. The README does not say that goint is more correct than Quint.
- **Done when** it replaces `quint verify --backend=tlc` in a real CI job, after running beside it for a while with equal results.

`goint verify` works. `internal/conformance/verify.go` has calls with these flags, and what Quint with TLC gives for them. The test in `cmd/goint` lists
where goint differs on purpose:

- It always looks for the observations of the module, since this costs no second search. It finds the way to one only with `--observation`, since this does. It warns about one that no state reaches.
- `--max-steps` is a limit, while TLC ignores it. There is also `--max-states`, with a default, and `--max-memory`, because an endless spec would
  fill the memory. The second one is for states that grow, as with a log without a bound: 30,000 of them can need 7 GB.
  A search that stops at a limit has an exit code of its own, so that a script cannot take it for a success.
- A violation has the exit code 1, and a mistake in the arguments or the spec 2. Quint gives 1 for both, so a script that expects a violation
  has to search the output, or else a misspelled name counts as one.
- It refuses to check nothing, unless there is `--no-invariant`. It warns if no step is possible, and about invariants that nobody checks, because an import hides them or
  gives them a prefix.

`goint check` works, too. It reads `goint.yaml`, as in `examples/oauth/goint.yaml`, and runs each entry as `goint verify` does:

| Key | Meaning |
|---|---|
| `module` | The module to check. goint finds it in the `.qnt` files beside `goint.yaml` |
| `init`, `step` | As the flags of `goint verify`. They count for the mutants of the model, too |
| `breaks`, `keeps` | One or more invariants that must be false in some state, and those that must hold. Without both, everything in the module holds, and some state reaches each observation |
| `mutants` | Only for a model that must hold, since an invariant could be false already otherwise. Each has a `name`, `breaks`, `old` and `new`. `old` occurs exactly once, and `new` replaces it. `in` names another file that the module needs |
| `changes` | For a mutant with several changes: a list of `old`, `new` and `in` |
| `testdata` | The files that `goint generate` writes: `module`, `histories` and `out`. See [manual/src/data-files.md](manual/src/data-files.md) |

Other keys come when somebody needs them: `file` for two files with the same module, `max-states`, `states` to notice a change that nobody
meant, and `skip` for files that nobody checks yet.

- An invariant that no variant and no mutant breaks is an error, since it could hold for no good reason.
- An invariant in one of the files that no model checks is an error, too. Otherwise a design could get lost, and its mutants still break.
- A module with an `init`, a `step` and something to check has to be in the list, unless a listed one imports it or has all of that, too.
- What a mutant breaks must be true without the mutant, also if it is no `invariant`, or one behind a prefix.
- A model does not check invariants behind a prefix. goint names them below its line. It does not evaluate them, since one could need values or
  time that the model has no use for. To check one, a mutant can name it in `breaks`, or the list can have a module
  that imports it without a prefix.
- A mutant that runs into a mistake, or whose text is not there, does not count as broken. It cannot add a comment to the spec, since
  that could hide more than its writer sees.
- `--run` checks only some, and turns off the rules about what the list lacks. It is an error if it finds none.
- The checks run side by side and share the limit on the memory. One that reaches it runs again alone, so that the others cannot make it fail.

### 4. Simulation and `run` tests

- `sim`, and `run` tests (`then`, `expect`, `reps`, `fail`), with the operators that they need.
- The upstream examples also contain `run` tests, which are more cases to check goint with.
- **Done when** the `run` tests of the upstream examples give the same results as with `quint test`, except for a published list with a
  reason for each.

Decisions:

- `--seed` gives other choices than in Quint, whose two evaluators also differ in this. The generator is part of goint, so that a seed gives the same
  run on every system and with every version of Go.
- The rules of a choice are those of Quint: which way `any` takes, and when `nondet` tries other elements. A test can pass or fail because of them.
- Samples run side by side, but the result is always that of the first sample that fails, by its number.
- Where the two evaluators of Quint differ, goint does as the one in TypeScript.
- A `nondet` is only possible in an action or a run, as the manual of Quint says. So no value is random, and `run` can remember states in which the invariants are true.
- `goint run` refuses `then` in a step, since it goes through a state in which nothing checks the invariants.
- `q::debug` came with milestone 6.

### 5. Cases and histories, and `mbt`

This was planned as two milestones. The format of the files and the Go package that reads them had to be designed together.

- The state graph, the choice of histories, the value of a definition, `goint generate`, `DIR/...`, and the public package `mbt`.
- **Done when**
  1. `goint generate` gives the data for every entry of the corpus: the cases that the existing tool gives, and histories with the same kinds of steps;
  2. all hand-written tests of the corpus that read such files work with `mbt`, without a helper of their own to read histories, and no table needs its own program to generate it.

Results, on 16 cores:

- The seven files of the corpus take 0.7 s, and the existing tool 53 s. The cases are the same.
- The six tests of the corpus compile with `mbt`, in a copy, and the data decodes into their types. They have not run on the real code yet, since they need a shared database. This is open.
- `mbt` does not make such tests much shorter: 2,346 lines became 2,322. Most of a test makes the real code take a step, and reads its database. The helpers around the tests went from 796 lines to 445, with
  the program for the largest table, which is gone.

How it is tested:

- The graph against a search that is as simple as possible, on the models of the suite and on random state machines, with 1 and N workers.
- The choice of histories against a direct version of the rule, on random graphs, and with the declarations, assignments and actions in another order. The amount of work is measured on large graphs.
- The rule for tables in each form of a table and in each place, for the writer and the reader. Paths in every way to name a list and a root, in pairs.
- `goint check DIR/...` with a design that a model, a module for data, or a test imports, directly or not, from the same directory or another one.
- Each kind of value in each other kind, and random values, read back and compared.
- `mbt/testdata/v1_*.json` must always be read. They never change.
- `TestWithGo` runs the example with a real `go test`, in a module of its own: with bugs planted in the server, and with changes of the spec and of a file that it imports.

### 6. The rest of the language

- ITF, and the remaining operators.
- **Done when** the upstream examples run, except for a published list with a reason for each.

Done. All 77 examples are part of the suite. `goint run` gives another result than Quint's TypeScript evaluator for three of them. `goint verify` does not get through three steps of 17 of them within 20,000 states, mostly since they have more.
[docs/differences.md](docs/differences.md) has both lists, and `TestExamples` fails if one of them is wrong.

Decisions:

- `q::debug` shows the messages of one sample, the one that goint explains. The messages of thousands of samples that run side by side are of no use. `goint verify` ignores them, as Quint does.
- `chooseSome` gives the first element in the order of goint, which is the smallest one for integers. The manual of Quint does the same in its example, and so does TLC.
- `allLists` is refused, since the manual says that it cannot be used in simulation or verification. `apalache::generate` is only for Apalache.
- `--out-itf` writes the states that Quint writes. The file has no time, so that the same call writes the same file.
- The number in the name of a trace depends on the flags, and not on the result, so that a script knows the name of the file.
- The sample that goint explains evaluates everything, also what the fast runs skip in a state that they know.
- `--mbt`, which adds the picks to a trace, is left out: `goint generate` has better data for tests.

### 7. `goint typecheck`

A command that only looks for mistakes in syntax, names, types and effects, for editors, hooks and libraries, which have no `init`.

Done. The other commands do the same checks before they run. It takes several files, and prints nothing if all is well. The exit code is 1 for a mistake in a spec, since that is the answer to the question here, and 2 if goint cannot answer, since the arguments are wrong.

### 8. Temporal properties

Not started. [Issue 1](https://github.com/ymmt2005/goint/issues/1) has the design: which formulas goint takes, how it searches for a loop that breaks one, and how it is tested.

### Not planned

These come only if somebody needs them:

- Inductive invariants, symmetry reduction, states on disk, a fingerprint mode.
- A language server or a REPL.

### 9. States in little memory

The search kept each state as a packed row of numbers in a hash table, with the state before it. This took about 40 bytes for each state of a model with
15 variables. An experiment measured what else is possible: the bits for the values of a state in `two_phase_7`, and the time of
a random lookup in a made-up set of 2 million rows with 15 variables, on one core:

| | Bits | Index | Lookup |
|---|--:|---|--:|
| Packed rows | 32 | 50 to 100 bits more | 0.2 µs |
| Wavelet tree for each variable | 24 | the same | not measured |
| Run-length Burrows-Wheeler transform, estimated from its runs | 41 | none | not measured |
| Trie of the sorted rows, as LOUDS | 12 | none | 0.8 µs |
| The same trie, as DFUDS | a bit more | none | 1.7 µs |
| LOUDS on bit vectors that can grow | more | none | 4 µs |

A search that goes level by level needs no random lookups, so LOUDS (level-order unary degree sequence) is the best of these. This is how it works:

- **Tables.** A `table` has sorted rows, for the states, and for each group of branches that read the same variables. The rows are in blocks of 256. A
  block is a trie: column by column, each node is a number and a bit that says whether it is the last child of its parent. There are no pointers and
  no index in a block, since it is quick to read all of it. A column with a single number takes nothing.
- **New rows.** Each worker collects rows on its own, without a lock. After a level, or when there are many, all are sorted, compared with the older ones
  in one pass, and written as new tries. Two tries of similar size become one, so there are few of them.
- **Filters.** A search with many small levels compares a few new rows with all older tries, and would decode a block for nearly each of them. So a run of
  tries gets a Bloom filter with 12 bits for each row once about twice as many blocks were read as it has. The filter tells for most rows that they are not in the run. If it is
  wrong, this costs time, and never a state. With a clock, new rows come behind all older ones. Then few blocks are read, however many levels there are, and the
  runs need no filter.
- **Numbers get longer.** A trie says for each column how many bits it uses, so the older ones stay as they are.
- **The order of the columns** has a large effect. Those with the fewest different numbers come first. A table changes the order while it is small.
- **Traces.** Nothing says how the search found a state, but its level. To show a trace, goint runs the steps of the earlier levels again: backwards for all
  states on a way to the last one, then forwards along the first way in the order of the spec. So a trace does not depend on the workers.
  Only after a limit it can: goint then repeats the last level in the order of the search until it has one step to each state in question.
- **The graph for tests** comes from running the steps of all states a second time, once their numbers are final.

What it costs:

- A counterexample takes up to about as long as the search before it. If several properties are false in the same level, it takes longer, and more memory than
  `--max-memory` allows, since goint keeps the states on the way to each of them.
- If a step needs hardly any time to run, sorting the new states takes longer than looking them up would. Such a model takes up to 1.7 times as long as with the hash table.
- Each level needs a pass, so a model with very many levels and few states in each is slower, too. 300,000 levels of one state take 0.9 s instead of 0.3 s.
  With some more states in each level, or with two counters that move on their own, it takes two to four times as long, and with 40 variables seven times. Without the filters, it would be much more.
  A filter does not help if tens of thousands of levels each lead back to the same old states, in many blocks. This can take ten times as long.
- It is much more only if there are also many branches that leave out different variables, since each of them has a table of its own: 20,000 levels with 60 of them take 7 s
  instead of 0.8 s.
- A trace looks at each state on its way whether a branch ran before. This can take a few times as long as the search if the way has tens of thousands of steps.
- After a mistake in a property, the search still looks at the other states of the level. After one in a step, it runs the rest of the level as well, but for
  one second at most. If that is not enough, it depends on chance which mistake it shows.
- `--max-states` can end later than it says: the workers count new states only from time to time.

## One meaning for a spec

Agreed and built on 2026-12-27, as a part of milestone 4. It replaced the packages `eval`, `effects` and `ir`, and `flatten.go` of `resolve`.

### The problem

Milestone 4 (`goint test`, `goint run`) had 12 review rounds, 28 to 39. In 10 of the 11 rounds after the first one, a finding was a regression from the fix of an
earlier round. The findings differ, but there are few causes:

| Cause | Rounds | Examples |
|---|---|---|
| A. When a value is computed, and who shares it, follows from flags that an analysis sets (`again`, `acts`, `draws`, `chosen`, `once`, `memo`), not from the program | 28, 29, 33, 35, 36, 37 | a `val` that keeps the value of an earlier state; a random value that is drawn twice, or never again |
| B. Operators travel through other operators while the spec is checked and evaluated. The effect checker, the flattener and the resolver each follow them in their own way, and each loses some | 31 to 39 | an assignment in an invariant that nobody sees; a valid spec that is refused; "This is a bug of goint" |
| C. `verify`, `run` and `test` compile the same expression in different ways | 30, 31, 37, 39 | `run` says "no violation", `verify` says that the spec is wrong |
| D. A limit for speed (4,096 expanded calls) changes results | 29, 32, 36, 37 | a test passes alone, and fails beside others |
| E. Names are strings, with scopes that a pass changes while it runs | 33, 36, 37 | "unknown name z#2" |
| H. The rules for a random element of a set that is only described (`choice.go`) are nowhere written down | 28, 29, 33, 34 | `run` tries without end, or gives up too early |
| F. Tests compare goint with Quint on right specs, and on the forms that somebody thought of | all | 504 specs with f(g), and none with `if (b) f(g) else f(g)` |
| G. Quint accepts what its manual forbids, and goint imitated that | 28 to 32, 34, 36, 38, 39 | a `nondet` in a value; an operator that gives an operator |

G is settled: the manual decides. A to E are one problem: the optimizing evaluator is the only definition of what a spec means. H is separate, and gets a rule and a test of its own.
By the estimate of an architecture review, the design prevents about 35 of 66 findings, and 10 of the 13 serious ones. The other 3 are H. The rest are single mistakes, such as in documents,
messages and interrupts, which the checks below have to find.

### The design

    source -> syntax -> resolve -> types -> lower (with the effect check) -> core -> exec -> check (verify)
                                      |                                                  \-> sim (run, test)
                                      \-> reference, only for tests

#### 0. Evaluation rules

One page says when everything is computed, and each rule has a recorded case of Quint. The manual decides what is valid, and this page when it is computed.

| What | When |
|---|---|
| A local value | It is a name for its expression. In one state, that has one value, so nobody can see how often it is computed. A mistake in it counts only if something uses it |
| A value as an argument | At the call, also if nothing uses it |
| An action as an argument | Where the body uses it |
| A parameter that is assigned to | It is the variable, and also its value at the call, which can be missing if nothing reads it |

A run goes through several states. There, a local value has the value of the state in which the run comes to its place, also if a later state is the first to use it. In Quint, it
is that of the first use, so that `val before = n  step.then(assert(n == before))` compares n with itself. `TendermintTest.qnt` of Quint's examples uses a local value in later
states, first in that of its place, so both rules are the same there. An action, a run and an operator have the state of the use.

To compute a value once and keep it is an optimization.

#### 1. A core language that cannot express the mistakes

Package `core` has Go types for two kinds of expressions, Value and Action. Package `lower` translates the checked program into it.

- An assignment and a `nondet` exist only as Actions. A Value has no place for them, so an assignment in an invariant cannot be built: `lower` reports it as a mistake of the spec.
  `then`, `reps`, `expect` and `fail` are Actions too, and `exec` takes them only in a test. A temporal formula is checked, but has no translation. (causes B and C)
- `and`, `or`, `implies`, `if` and `match` have nodes of their own, since a part of them may never be evaluated.
- No operator is a value while the spec runs. Nothing is recursive, so a call that passes an operator or an action, or that assigns to a parameter, is written out with its arguments.
  A definition that gets only values is translated once, and shared by its calls. A program with more than 5,000,000 expressions after that is an error, and never evaluated in
  another way. The first plan had shared copies of definitions, with a key for each combination of operators. That turned out not to be needed: written-out calls are simpler, and as
  fast. (causes B and D)
- Names are pointers to their definitions. (cause E)
- The effects are checked while the program is translated, by the same code. A definition is also checked by itself, with parameters of which nothing is known, and only mistakes that do not
  depend on them count.
- `lower` counts the states that a run goes through. A local value or a variable that is an argument, and is used after the run has moved on, is marked as kept: it has the value of the
  state at its place.

#### 2. A reference evaluator

A small interpreter for tests, of the checked source and not of the core. Otherwise a mistake of `lower` would be in both. It has environments and closures, and no optimizations, copies
or parallelism. It shares only the built-in operators, which are compared with Quint. For an Action it gives all next states, and for a Run the set of its outcomes.

#### 3. One evaluator of values, and two small ones of actions

All commands share the compiled Values. `verify` needs all next states and has to go back in an `all`, while a run takes one way and must not go back. So each has its own small compiler of
Actions. The optimizations stay, each with a switch (`exec.Optimization`), and may change only the time. There is one exception: `exists` and `forall` that know
their result can stop before a part that would list `Int` or `Nat`, which is an error (`hiddenIntTest`). The result is still right.

#### 4. What stops a regression

All of these run before a review. 1 to 3 are in `go test`, with recorded results where they need Quint. 4 and 6 are done by hand, and their programs are not in this repository yet.
1. Reference against evaluator, on random specs, the models, the tests and Quint's examples: the same next states, the same verdict, the same mistake. With every optimization on, with each one off, and
   with none (`TestExecOf...`).
2. `run` and `test` against `verify`: a state of `run` is one of `verify`, and no command accepts a spec that another one calls wrong.
3. Wrong specs on purpose: an action, a `nondet`, a temporal formula or an operator in each place of each construct, directly and through each kind of helper. goint has to refuse what Quint
   refuses, or the difference is listed.
4. Old against new: both versions on every spec that we have, with all probes of the reviews. Every change of an output needs a reason.
5. A test for a finding covers its construct in all positions, not the form in the report. A safety check is removed only if a test shows that the new code catches what it caught.
6. A test of the tests: change each condition and each assignment in `lower` and `exec`, one at a time, and see that a test fails. This takes about an hour, so it is for larger changes. A change
   that no test notices means that a test is missing, until there is a reason why it cannot matter.

### Costs

- goint lost the way to evaluate Quint's own JSON. The comparison with the program that `quint compile` makes is gone too. In its place, the results are compared: with Quint, TLC
  and the reference.
- Speed: the same or better. `goint verify` on two_phase_7 takes about 15% less time than before.
- A trace shows the definition that does something. If `logged` is only another name for `store`, it shows `store(k = 1)`.
- Quint computes a local value when something first uses it, and lets a failed way of `any` leave its state behind (memos 38 and 42). goint does neither. See `docs/differences.md`.

### Exceptions to "the manual decides"

By its modes, these are not allowed, but Quint's own examples use at least three of the four. goint keeps accepting them, in one list: `all` in a `val`, `assert` in a `pure val`, an
`action` with a `then`, and a `nondet` in front of a `then`.

### Alternatives

- Keep the design and add only the tests of section 4. Cheaper. The tests would find more, but each fix still changes flags that all commands share.
- Only the reference evaluator, and use it for `run` and `test` too, since speed matters less there. Then two evaluators have to agree for users, and not only in tests.

## How goint itself is tested

A checker that misses a violation is worse than no checker. So:

- **The conformance suite** in `internal/conformance/`. It is public, and says what "compatible with Quint" means:
  - Its specs cover every built-in operator that goint supports, with the rare cases, and every way to combine actions.
  - `syntax.qnt` and `refused.txt` are for the parser: goint must read the same tree as `quint parse`, or refuse the text as Quint does.
  - `go run ./internal/conformance/gen` records what Quint gives: the value or error code from both of its evaluators
    (TypeScript and Rust) and from TLC, and the state counts and results of TLC. The records are checked in, so the tests need only Go.
  - **TLC decides** about states and properties of a model, and about `/` and `%` with negative numbers. **The evaluators decide** about the
    value of other expressions. The suite compares every expression with both, and lists each difference with its reason.
  - Quint's two evaluators do not always agree. goint must then agree with one of them, and the recorder prints these cases.
  - A key with several values, in `Map` or `setToMap`, is an error, since the evaluators, TLC and Apalache each take another one.
  - If a condition fails for some element, `exists` and `forall` fail, whatever the order. The exception is a part that would list `Int` or `Nat` (`hiddenIntTest`). This is what the TypeScript evaluator does. TLC
    and the Rust evaluator may stop before they get to that element. So goint can report a mistake where TLC finds none.
    That is the safe direction.
  - Where goint differs from both evaluators on purpose, the test lists the case with the reason. An example is a nested call of an
    operator with an operator as its argument: both evaluators give a wrong value, and TLC gives the same as goint.
  - A test compares goint with the list of all operators of Quint. Each one is supported, or has a reason why not.
  - Known gap: for models, the suite compares the number of states and the results of properties, but not the states themselves.
    TLC could check that each state is in the set that goint found.
  - Each milestone adds its part: syntax in 1, types and effects in 2, both with their error codes, and `run` tests in 4.
- **Examples.** `examples/oauth/` has models of public protocols, with checks and mutants. The suite runs all of them with goint, and
  compares the results with TLC. `examples/login/` has a server with tests against its spec.
- **Differential tests.** For each spec of the corpus, compare with `quint`: AST, types, number of distinct states, result, and
  length of the shortest counterexample.
- **Generated specs.** `internal/specgen` writes random specs, always the same for a seed. The suite stores only what Quint and TLC say about them, with a
  hash of the specs. So a change of the generator needs new records, and `gen -only random -kind KIND -first N` looks at other seeds than those recorded.
  - From the grammar of Quint: texts that use every rule and every choice in it, and the same with one part damaged. goint must accept what Quint accepts.
  - From the types: every operator and construct that cannot fail, in every place of every other one. Then random nested values, also ones that fail, with calls of
    operators and definitions that give one, and modules with constants, instances and exports. The value or the code of the error must be the same.
  - Correct specs with one small change, such as another name, qualifier or type. goint must find the mistake if Quint does.
  - State machines with helpers that take operators and actions. The number of states, each invariant, and each `run` must be as with TLC and `quint test`.
  - Without Quint: `goint run` must find what `goint verify` finds. The settings that only make goint faster must not change a result. An operator without a
    mistake must pass through layers of helpers, and a `nondet` hidden in it must not change a result.
- **Limits refuse, and never change a result.** goint has limits on the size of values, and compares large sets by their description. Tests
  run random set operations, all cases of the conformance suite and its models again with tiny limits. Each result must be the same, or an
  error that says that something is too large. Without this, a wrong shortcut for large sets once hid a violation.
- **Properties of the search.** The result is the same with 1 and with N cores, and each step of a counterexample is
  replayed on its own.
- **Fuzzing** of the parser: it must never panic.
- **Upstream fixtures**, with attribution.

### Manual

[The manual](https://ymmt2005.github.io/goint/) is for users, and in English only. Its text is in `manual/src`, and [mdBook](https://rust-lang.github.io/mdBook/) makes the site from it.

- It explains goint and not the language, for which it links to Quint's documentation. What only developers of goint need stays outside: this plan, `docs/differences.md` and `docs/quint-issues.md`.
- `TestManual` runs each command in it and compares the output, so no example can be out of date. It also compares the tables of `goint.yaml` with `goint.schema.json`. `UPDATE=1 go test -run TestManual ./cmd/goint` writes what is right.
- The specs and code in it are files in `manual/examples`, with tests in Go and Python.
- `mdbook serve manual` shows it while you write. [aqua](https://aquaproj.github.io) installs mdBook and lychee, which checks the links.

### CI

- `.github/workflows/manual.yaml` builds the manual and checks the links in it. On `main`, it publishes it on GitHub Pages.
- `.github/workflows/release.yaml` publishes a release when `main` gets a new version in `cmd/goint/version.go`, such as `0.2.0`. So a pull request with that change makes the release. It also has the release notes for users, as `docs/releases/v0.2.0.md`: what is new, in groups, and what somebody must change. A test fails without them. Nobody makes a tag or a release by hand. Immutable releases are enabled for the repository, so the tag and the files cannot change later. The workflow checks the attestation that GitHub makes for such a release.
- `.github/workflows/test.yaml` runs `go vet` and all tests on Linux and Windows, for each push to `main` and each pull request. On Linux, it also runs the race detector on all packages but the
  conformance suite, and checks the format of the code, `go.mod`, and that everything compiles for macOS.
- `.github/workflows/quint.yaml` runs once a week. It records the conformance suite again with the newest Quint and TLC, and fails if a file in `testdata` changes. Each part is a job of its own, and one job before them downloads Quint for all. If it fails for a new release, look
  at the differences, follow the ones that are right, and commit the new records. This is the only place that needs Node.js and Java.

## Risks

| Risk | What we do |
|---|---|
| The evaluator is too slow in Go | Milestone 0 measures this before anything else is built |
| Type inference with row polymorphism is subtle | Compare with Quint on every definition. Ask for an annotation where inference is unclear, and never guess |
| A difference in semantics gives a wrong "ok" | Differential tests, and running beside TLC in milestone 3 |
| Quint changes quickly: `invariant` and `observation` came in 0.34, in November 2026 | State the supported version. A weekly CI job runs the newest Quint, and reports differences |
| The scope grows towards Apalache | Non-goal, with a working alternative on the same files |

## License

Apache-2.0, the license of Quint, quint-connect and Apalache. goint ports behavior and test fixtures from Quint, so it keeps
their notices.

The private corpus stays out of this repository. Public tests use the upstream examples and specs written for goint.
