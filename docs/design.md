# The design of goint

goint checks [Quint](https://quint.sh) specs, and tests real code against them, in a single Go program: no Node.js, no JVM, no downloads at run time, no cgo.

This document has the decisions behind goint and their reasons. How a part works is in the comments of its package, such as `go doc ./internal/check`.
[The manual](https://ymmt2005.github.io/goint/) is for users, and [differences.md](differences.md) lists where goint differs from Quint on purpose.
Nearly everything that was planned is built. [What is open](#what-is-open) lists the rest.

## Goals and non-goals

goint reads the **same `.qnt` files** as Quint, and follows its latest release. It is another implementation, not another language. So the official tools stay usable: the editor plugins, Apalache for symbolic checks, and
`quint` itself as the oracle that goint is tested against.

A check in the same process has no startup cost. With Quint and TLC, a model with 5 states takes about 3 seconds, nearly all of it for starting programs and translating. Without that, a check can be an ordinary test, and a project can afford many of them:

- A *mutant* is a spec with one deliberate mistake, which an invariant must notice. A *variant* is a worse design that must break an invariant.
- An *observation* is something that some state should reach.
- *Cases* and *histories* are data from a spec, with which a test asks the real code.

Not goals:

- **Symbolic checking, and proofs for all values of the constants** (Apalache, Veil). These need an SMT solver. The mature ones are C++, and we found no pure Go solver that covers what Apalache needs. A user can still run
  `quint verify --backend=apalache` on the same file.
- **TLA+ input or output.** goint has no need for TLA+.
- **Quint's random runs for a given seed.** Seeds are reproducible within goint only.
- **An editor plugin.** The existing ones work on the same files.

Others in Go: [quint-connect-go](https://github.com/senna-lang/quint-connect-go) replays traces in `go test`, and runs `quint` to get them. [kripke](https://github.com/matejch/kripke) and
[diexodos](https://github.com/haru0017/diexodos) are explicit-state checkers for models in Go code.

## Architecture

```
 .qnt ──► syntax ──► resolve ──► types ──► lower (effects) ──► core
                                   │                             │
                                   ▼                             ▼
                               reference                exec (closures over values)
                            (only for tests)               ┌─────┴─────┐
                                                           ▼           ▼
                                                         check        sim
                                                      (all states)  (random)
                                                        │     │        │
                                                        ▼     └───┬────┘
                                                    datafile ──►  ▼
                                                        │     cmd/goint
                                                        ▼
                                                  mbt (go test)
```

| Package | Content |
|---|---|
| `internal/syntax` | Lexer, parser, AST with positions |
| `internal/resolve` | Files, modules, imports, instances, names |
| `internal/types` | Type inference |
| `internal/lower` | Checks which variables a definition reads and updates, and translates to `core` at the same time |
| `internal/core` | The program that runs. It has values, actions and the formulas of temporal properties, but no operators as values |
| `internal/compile` | From a module to its program, with all checks |
| `internal/value`, `internal/builtin` | Immutable values, and the built-in operators for them |
| `internal/exec` | Compiles `core` to Go closures, for a search and for a run |
| `internal/reference` | A slow and simple evaluator that says what a spec means. Only tests use it |
| `internal/check` | The search through all states |
| `internal/sim` | Random runs, and `run` tests |
| `internal/datafile` | The data for tests |
| `internal/suite` | Reads `goint.yaml` |
| `internal/mutant` | Reads the comments of a spec that goint acts on: the mutants, and what the code must refuse and answer. For histories, it puts definitions in the place of the latter |
| `internal/paths` | Which file or directory a path stands for |
| `internal/itf`, `internal/report` | Traces for other tools, and for people |
| `internal/temporal` | [Temporal properties](temporal.md) as formulas on a graph, the checkers of a loop and of a proof, and what puts conditions with the same value together. Small, since an `[ok]` depends on it |
| `internal/temporal/search` | Finds the loop or the proof, and also a state after which a fairness cannot be kept. Nobody has to trust it, unless it finds no such state |
| `internal/temporal/judge` | Says what is right for small graphs, in the simplest ways. Only tests use it |
| `internal/conformance`, `internal/specgen` | The conformance suite, and random specs for it |
| `proofs` | The proofs of [temporal.md](temporal.md) for Lean, and programs that are proved right, to compare the Go code with. Only tests use it |
| `cmd/goint` | Command line |
| `oss` | [Models of others](../oss/README.md) with tests of real systems, to measure how many mistakes the histories find. Each one is a Go module of its own |
| `mbt` | Public: cases and histories in Go tests |
| `goint`, in the root | Public: searches, random runs, single steps and the outline of a module, for tools that bring their own commands and reports. It only changes the types, so that the packages below can change. Everything else stays internal until somebody needs it |

## Principles

- **The manual of Quint decides what is valid.** Where Quint accepts what its manual forbids, goint refuses it. There are [a few exceptions](differences.md#effects), since Quint's own examples use most of them.
- **Strict where Quint is silent.** goint reports what would make a check pass without checking anything, such as an invariant that an import hides, or a step that is never possible. A search that stopped at a limit is "incomplete", and never "ok".
- **Limits and optimizations never change a result.** What gets too large is an error, and is not computed in another way, with these exceptions, whose results are still right: `hiddenIntTest` in [differences.md](differences.md#tests), and temporal properties, which goint [tries to decide in more than one way](temporal.md#turns). Histories can promise less: `goint generate` leaves out pairs of facts that do not fit into the limit on the steps, and takes random runs for a model that is too large to visit. A test with them is better than none, and goint says so in the output and in the file.
- **The same on Linux, Windows and macOS**, with the same defaults. So goint uses only what the standard library has on all three.
- **Few dependencies.** goint needs only the standard library, and one package to read YAML.
- **goint does not copy the rules of others.** It asks the JSON package, the go command or the system, or it takes only input for which there is no doubt. Its own versions of such rules were the source of most bugs in the data files.
- **What does no harm in normal use is a limitation in the documents**, and no code.

## The front end

**The parser is written by hand**, and not made with ANTLR. The grammar of Quint has TypeScript actions in it, so it cannot be reused as it is, and ANTLR adds a dependency at run time.

**A module that is imported as it is exists once**, and an instance is a copy of the module and of what it imports. Quint breaks this rule in some cases, which [quint-issues.md](quint-issues.md) lists, and goint does not follow it there.

**The rules for types and effects are those of Quint, but not the algorithms.** So goint accepts some correct actions that Quint refuses. Such a spec does not work with Quint.

## One meaning for a spec

There is no TLA+ in between, so names, types and positions survive into every error and trace. All commands run the same program, and every rule about the meaning of a spec has one place.

This was not so at first. Flags of an analysis decided when a value was computed, operators were passed through other operators while the spec ran, and each command compiled expressions in its own way. Each fix of a bug then caused the
next one. These decisions replaced that:

- **The core language cannot express the mistakes.** A value has no place for an assignment or a random choice, so an invariant that changes the state cannot be built, and is found as a mistake of the spec.
- **No operator is a value while the spec runs.** A call that passes an operator or an action is written out with its arguments, which is possible since nothing in Quint is recursive. Sharing copies of a definition, with a key for each combination of
  operators, turned out not to be needed: written-out calls are simpler, and as fast.
- **The effects are checked while the program is translated**, by the same code. So the check and the program cannot disagree.
- **`internal/reference` states when everything is computed**, and evaluates specs by these rules without any optimization. If it and `internal/exec` disagree, it is right. It reads the source and not the core, since a mistake of the
  translation would be in both otherwise.
- **All commands share the compiled values.** Actions have a small compiler for each of these: a search needs all next states and has to go back, while a run takes one way and must not go back.

We considered cheaper ways. More tests alone would find more bugs, but each fix would still change flags that all commands share. With the reference evaluator for `run` and `test`, two evaluators would have to agree for users, and not only in
tests.

## The search

The search goes level by level, on all cores. It is exact: goint compares states in full, and not only a fingerprint of 64 bits, so no state is lost to a collision. The same spec always gives the same counts, and the same shortest counterexample,
however many cores run it, unless a limit or a mistake in a step ends the search.

**A step is split at its `any` into branches.** If two states agree on the variables that a branch reads, it runs for only one of them. Many specs have variables that only record something for an invariant, so this saves most of the work in
some models. For this, goint keeps the combinations of values on which the branches ran. Some of these tables save nearly nothing, but whether they will help shows only later.

A mistake in finding out what a branch reads would hide states, and so violations. So every run of a branch also records what it really reads, and goint stops with an internal error if the analysis missed something.

**The search notes nothing about a step**, since that would need more memory than the states. For a counterexample, goint goes backwards from the last state, and runs the steps on the way again.

### States in little memory

goint numbers the different values of each variable, so a state is a row of numbers. Before we chose how to store the rows, an experiment measured the bits for a state in `two_phase_7`, and the time of a random lookup among 2 million made-up rows with
15 variables, on one core:

| | Bits | Index | Lookup |
|---|--:|---|--:|
| Packed rows | 32 | 50 to 100 bits more | 0.2 µs |
| Wavelet tree for each variable | 24 | the same | not measured |
| Run-length Burrows-Wheeler transform, estimated from its runs | 41 | none | not measured |
| Trie of the sorted rows, as LOUDS (level-order unary degree sequence) | 12 | none | 0.8 µs |
| The same trie, as DFUDS (depth-first unary degree sequence) | a bit more | none | 1.7 µs |
| LOUDS on bit vectors that can grow | more | none | 4 µs |

A search that goes level by level needs no random lookups, so sorted tries win although a lookup in them is slow. New states are sorted, and compared with all older ones in one pass, so the workers need no lock, and the table no index. The weak spot is
a search with very many small levels, for which filters save most of the passes.

The price, against the hash table of goint 0.1.0: a counterexample can take as long as the search before it. A model with very cheap steps takes up to 1.7 times as long. One with tens of thousands of small levels takes two to seven times as long, and about ten times in the worst case
that we found.

## The commands

- **The exit codes tell apart** a violation, a mistake in the spec or the arguments, and a search that stopped at a limit. Otherwise, a script that expects a violation would take a misspelled name for one.
- **A search has limits by default**, because an endless spec would fill the memory. The one on the memory is for states that grow, as with a log without a bound.
- **An invariant that no mutant and no variant breaks is an error in `goint check`**, since it could hold for no good reason. So is one that no model checks. Otherwise a design could get lost, and its mutants still break.
- **A mutant is a comment above the code that it changes**, and not an entry in a list. Whoever changes a rule sees its mutants, and the change of both is one piece of a review.
- **A mutant repeats the code that it takes out**, although it stands right above it. Otherwise, one that takes out a line would take out more without a word as soon as somebody joins two rules in it.
- **goint does not guess what a mutant means.** An unknown word, a line that belongs to no mutant, and several models that could check it are errors. A mutant that goint skips looks the same as one that is fine.
- **goint checks only the temporal properties that somebody names**, on the command line or in `temporal`. Most `temporal` definitions are parts of others, such as a fairness, or false without one. So one that nobody names is no gap in the list.
- **Each temporal property has its own answer.** So a mistake in one hides nothing about another, and the user knows which one to look at.
- **The random numbers are part of goint**, so that a seed gives the same run on every system and with every version of Go.
- **A random run shows the first sample that fails, by its number**, although the samples run side by side.
- **`--mbt` of `quint run` is left out.** It adds the choices to a trace, for tests. `goint generate` has [better data](https://ymmt2005.github.io/goint/moving-from-quint.html#in-place-of-quint-run---mbt) for that.

## Testing code against a spec

[quint-connect](https://github.com/quint-co/quint-connect) replays random runs, which rarely reach deep situations. goint can visit all states, so it chooses the runs by what they cover. The manual has [the rules](https://ymmt2005.github.io/goint/choosing-histories.html) and [the format](https://ymmt2005.github.io/goint/data-files.html),
and [examples/login](../examples/login) an example.

- **goint chooses the histories, and not the author of the spec.** Until version 0.3, the author said with a variable `kind` what makes two steps different. That is easy to get wrong, and nothing notices: the test passes, and some steps are never tried. Each pair of facts with each action found more
  mistakes in real code than the best `kind` that we had. If there are too many, goint says so, and never makes a smaller choice without a word.
- **Comments say what the code must refuse and answer.** Before, a module with histories had to repeat each condition of the design as a reason, and to do nothing if there was one. The three examples had files with 139 lines for that. Now the design itself is enough, and has fewer states, since no variable remembers the reasons:
  for the example with OAuth, 5,208 instead of 28,775. goint finds the same planted mistakes in the code of the examples.
  - goint cannot tell a rule of the code from a limit of the model. Both are a condition. So the author must say it, and goint lists the conditions without the comment.
  - **Below a refusal, a mistake is none, and what has one is unknown.** An unknown condition forbids nothing, and all others count, so the order of the conditions does not matter. A call can lack an unknown choice, which the code may make, but not an argument. We first ended the call at the first such place,
    and then the code had to refuse calls that no test can make, or that the spec allows with one more choice. Before that, only conditions with a comment could have a mistake there. But it is usual that a condition protects the next line,
    such as "the flow exists", and the code stops at the first one, too. A mistake in the spec that is not below a refusal is still an error.
  - goint evaluates an answer at the end of the whole step. Before that, something after the action can still forbid it, also for the values that the answer does not allow for.
  - For the histories, goint reads each comment as a `val` in front of the condition. So names, types and effects need no rules of their own, and Quint and the other commands see only a comment.
- **A history goes on after the step that it is for**, while a next step has something new, and then for up to three more steps. In our first version, each history ended at its step, so no later step could show what this one had broken inside of the code.
  AI agents that did not know how goint chooses planted mistakes in code, and we ran the histories of both versions against it. In our implementation of MongoDB's [storage model](https://github.com/mongodb-labs/vldb25-dist-txns), the first version found 31 of 40 mistakes with 13,722 steps, and this one 37
  with 8,064. In the Raft library of [etcd](https://github.com/etcd-io/raft), with three servers, it was 24 of 40 with 64,037 steps, and now 32 with 41,997.
- **goint chooses twice, and takes the choice with fewer steps**: once it begins with the nearest step that has something new, and once with the farthest one. Each of them can need several times as many steps as the other, and nothing in a model says which. In our implementation of
  MongoDB's model, the nearest one is better, and in Raft the farthest one.
- **The limit on the steps also protects the memory.** All steps of a deep model can be billions, more than any memory has room for. So goint gives up at 2,000,000, or at 20 times a larger limit. If not all pairs fit, a history for pairs goes on for at most 100 steps.
  Otherwise, the first one could take all the room, and the rest of the model would have none. Histories that end at once have more different pairs in some models, but found fewer mistakes in Raft and in our implementation of MongoDB's model.
- **Histories that do not fit into the limit are a warning in `goint generate`, and an error in `mbt.Spec`.** They still have each fact and notice each mutant, and in a Raft model with three servers, 100,000 of 319,160 steps found all real bugs that the model can show. So an error would only take away something useful.
  But nobody reads the log of a Go test that passes. The file says what is missing, too, since it stays long after the warning is gone.
- **A model that is too large gets random runs, and a warning.** An error would help nobody: a real cluster has three or five servers, and a model of it can have more states than any memory. We tried cleverer choices, such as the pairs of a part of the
  states, runs that prefer a new pair or a rare action, and runs from rare states. With as many steps, none of them found more mistakes in Raft and in TiKV than uniform random runs, since a part of the states says little about the rest.
  - goint keeps the best of each 10 runs. So a rare mutant is noticed more often. With 40 planted mistakes that nobody had looked at before the rule was fixed, five tries found 39.2 on average in Raft with five servers, and as many
    steps of runs without this choice 33.8. In TiKV, it was 37.8 and 36.6.
  - It never keeps the same run twice. A model with an end has few different runs, and a file with thousands of copies would only look like much.
  - A run takes a step that changes nothing only once from the same state, and one step of four is a call that the code must refuse, if there are such calls and others. Otherwise, a model that can refuse a lot spends its runs on refusals.
    With 100 steps, the histories for our examples then found 17 of 22 planted mistakes, and 19 with a share for refusals. A half or an eighth gave the same. But a step that changes something can come again, such as a message that arrives twice.
  - A run has up to 100 steps. With 25 or 50, the runs found fewer mistakes in Raft, and lengths by chance from 20 to 300 were no better. 40,000 steps is a default that a test repeats in seconds. More steps find more.
  - There is no seed to set. A test should not change from day to day, and the next seed is no better than this one.
- **The choice has an order for everything.** Where several steps are equally good, the first one in a breadth-first search counts, or the last one if goint begins with the farthest step. From a state, the search goes to the next states in the order of their values, one variable after another by name, and then
  by the action and its data. So the histories are the same on every computer. The two first extra steps change a variable that some step reads, and the last one changes only others.
- **Histories take different ways to the same state**, since code can remember more about the way than the spec does. The gain is small: with 127 other mistakes in our implementation of MongoDB's storage model, 112 instead of 107, and in Raft and TiDB no difference that is worth a word.
- **A step of a history has the name that Quint gives it** in `mbt::actionTaken`, but all arguments and choices of the action as its data. Quint names only the choices, and a test cannot repeat `moveTo(1)` without the number. We know these differences.
  In the first ones, a test needs to know what to do, and Quint's name does not say it:
  - If the chosen alternative of an `any` names no action, goint takes the one around it. Quint has an empty name, or for an `any` in an argument of an action, the name of that action.
  - If nothing names an action, the name is that of the step: `step`, or `historyStep`. Without any `any`, Quint says `step` also for an action with a name.
  - An `any` in an operator that gets another operator, or in an action that gets another action, has the name of what it chooses. Quint has an empty name.
  - If an operator that is an argument is a lambda, an action in it counts, as `up` in `apply(k => up(k))`. Quint says `apply`.
  - A condition that is declared as `action` counts only where it is a part of the step, as in `all { check(1), ... }`. In an `if`, in a `val` or as an argument, it does not.
  - Quint runs the arguments of a call before the call. So if a call gets several actions, Quint has the name of the first one, and goint that of the one that the call uses first.
  - If actions get other actions in several layers, and the innermost one is not a call, such as `n' = 1`, the name can be that of an inner layer.
- **There is one path.** `mbt` reads the same JSON, whether it comes from a file or from a spec. So the format has one writer and one reference reader.
- **The author of a spec does not think about the file**, and writes the cases in the form that is natural for the spec. The files are not compact: compressed, a compact form was not smaller, each reader would have to resolve its keys, and nobody could
  read a change. It could come as version 2, without a change of any spec.
- **A test cannot test nothing, and cannot overlook a change of the spec.** An empty table, a field that only the data has, and one that gets nothing from the data are errors.
- **A file outside of the Go module of the test is refused.** `go test` does not notice when it changes, and would show an old pass. A symbolic link would solve this, but not for a CI job that chooses its tests by the changed files, and not for Git on Windows.
- **`goint generate` does not look for files that no list has any more.** For this, it would have to see the whole repository, and know which files are its own.

Left out, and why:

- **Go types from a spec.** In the tests that we ported, these are 20 lines, and they group the variables by what the test does with them. A generator cannot know that. A mistake in them is an error at once.
- **A scheduler to hold code between two steps.** In the only example that we have, it is one piece with the client of a database. What is left without that is a pair of channels.

## How goint itself is tested

A checker that misses a violation is worse than no checker. So:

- **The conformance suite** says what "compatible with Quint" means. It has every operator, every way to combine actions, wrong specs on purpose, the examples of Quint, and the models in [examples/oauth](../examples/oauth). Its records of what Quint and TLC say are checked in, so
  the tests need only Go.
  - **TLC decides** about states and properties of a model, also temporal ones, and about `/` and `%` with negative numbers. **The evaluators of Quint decide** about the value of other expressions. If they do not agree, goint must agree with one of them.
  - Each difference is in [differences.md](differences.md) with its reason. A test fails if one is missing there.
  - `exists` and `forall` fail if the condition fails for some element, also if another element decides the result. TLC and the evaluator in Rust may stop earlier, so goint can report a mistake where they find none. That is the safe direction.
- **Random specs**, always the same for a seed, are compared with Quint, too. They find combinations of which nobody thought.
- **Two ways to one result.** The reference against the evaluator, with every optimization on and off (`exec.Optimization`). The states of `goint run` against those of `goint verify`. One worker against many. Tiny limits against none: a wrong shortcut for
  large sets once hid a violation.
- **Each answer about a temporal property is checked** while goint runs, by code that is much simpler than the search. The tests give that code wrong proofs of each kind, and for small graphs thousands of others, one after another. It must refuse them.
- **Lean checks the theory of temporal properties**: that the rules of a proof are right, and, for a simple model of the search, that no way to search can take an answer away from another one. Lean knows nothing about the Go code, so the checker of a proof, and what puts conditions together, exist a second time, as programs in Lean that are proved right. A test compares both step by step, for right and wrong
  proofs. [The proofs](../proofs/README.md) say what is only a model, or is not covered. Users never need Lean, and CI runs it if a change can matter for it.
- **Private specs** can be checked in the same way, with `GOINT_CORPUS`. They stay out of this repository.

A test for a bug covers its construct in all positions, and not only the form in the report. A safety check is removed only if a test shows that the new code catches what it caught.

What the README says about correctness must be something a reader can check. It does not say that goint is more correct than Quint. The [benchmark](../benchmark/README.md) is only about Quint with TLC, and fails if the two find another number of states.

## Manual, releases and dependencies

The manual explains goint and not the language, for which it links to Quint's documentation. A test runs each command in it and compares the output. `UPDATE=1 go test -run TestManual ./cmd/goint` writes what is right.

Every week, a workflow looks for a release of Quint that the records are not from, and records the conformance suite again with it. If it fails, look at the differences, follow the ones that are right, and commit the new records.

**A pull request that changes `cmd/goint/version.go` makes a release**, and has its notes in `docs/releases`. Nobody makes a tag or a release by hand, and a release cannot change later.

**The manual online is that of the newest release**, since the same workflow publishes it. So it has no feature that a user cannot download yet, and a correction of it waits for the next release, too. To read that of `main`, run `mdbook serve manual`.

On the first day of each month, a workflow opens an issue with the text of `.github/DEPENDENCY_PASS.md`. The updates in it are made with skills of Claude Code. `.claude/dependency-updates.md` has the rules for choosing and reviewing a release. An update
by hand follows them, too.

## Risks

| Risk | What we do |
|---|---|
| A difference in semantics gives a wrong "ok" | The conformance suite, the reference evaluator, and running beside TLC in a real project |
| A mistake in the search for temporal properties, or in the theory behind it, gives a wrong "ok" | A small checker for each answer, and Lean for the rules of a proof |
| Quint changes quickly | State the supported version, and look for a newer one to compare with every week |
| The scope grows towards Apalache | Non-goal, with a working alternative on the same files |

## What is open

- **Long use beside TLC.** goint should give the same results as `quint verify --backend=tlc` in the CI of a real project for a while. `mbt` has not been used against a real code base yet.
- **Gaps in the tests.** For models, the conformance suite compares the number of states with TLC, but not the states themselves. Some comparisons were done by hand, and their programs are not in this repository: the types of random programs against
  Quint, the choices in a trace against `quint run --mbt`, and a test of the tests, which changes each condition in `lower` and `exec`. It takes about an hour, so it is for larger changes. A change that no test notices means that a test is missing.
- **Only if somebody needs them:** `allLists`, inductive invariants, symmetry reduction, states on disk, a fingerprint mode, a language server, a REPL.

## License

goint has the license of Quint, quint-connect and Apalache. It ports behavior and test fixtures from Quint, so it keeps their notices.
