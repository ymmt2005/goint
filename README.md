# goint

[![Test](https://github.com/ymmt2005/goint/actions/workflows/test.yaml/badge.svg)](https://github.com/ymmt2005/goint/actions/workflows/test.yaml)
[![Release](https://img.shields.io/github/v/release/ymmt2005/goint)](https://github.com/ymmt2005/goint/releases)
[![License](https://img.shields.io/github/license/ymmt2005/goint)](LICENSE)

**A fast model checker for [Quint](https://quint.sh) specs, in a single program.**

Some mistakes only happen if two things come in just the wrong order. Tests rarely find them. goint tries **every** order: it visits each state that your
spec can reach, and shows the shortest way to a mistake.

- **Quick enough to run whenever you save.** A small model takes milliseconds, and 1.7 million states take 1.6 seconds and 186 MB. [See the benchmark](#benchmark).
- **Nothing else to install.** One file of 6 MB for Linux, macOS or Windows.
- **No dialect.** goint reads your `.qnt` files as they are, and [is tested against Quint](#does-it-give-the-same-results-as-quint) itself.
- **It tests your code, too.** From a spec, goint chooses short lists of steps in which every two circumstances meet, such as a payment while the last ticket is gone. For a model that is too large to visit, it takes random runs, and says so. Run your code through them, [in Go](https://ymmt2005.github.io/goint/go.html) or
  [in any other language](https://ymmt2005.github.io/goint/other-languages.html). [This is how many mistakes they find](oss) in etcd, TiDB and Kafka.
- **It finds what never happens.** Does every request get an answer, however unlucky the order? [Temporal properties](https://ymmt2005.github.io/goint/temporal.html) ask that, and goint proves each `[ok]` before it says it. [Why you can trust it](#can-you-trust-an-ok).
- **It checks your checks.** A [mutant](https://ymmt2005.github.io/goint/mutants.html) puts a mistake into a spec, to prove that an invariant notices it.

goint would not exist without Quint. The Quint team made formal specs something that a programmer likes to read and write. The language, its
manual and its examples are their work, and so are the editor plugins and the other tools, which all keep working on your specs. goint is an independent
project that adds one more way to run them.

**[Read the manual](https://ymmt2005.github.io/goint/)** · [Your first check](https://ymmt2005.github.io/goint/first-check.html) · [Testing code](https://ymmt2005.github.io/goint/testing-code.html) · [Moving from Quint](https://ymmt2005.github.io/goint/moving-from-quint.html) · [Releases](https://github.com/ymmt2005/goint/releases)

## Install

Download a program from the [releases](https://github.com/ymmt2005/goint/releases), for amd64 or arm64. Or with Go 1.27 or later:

```
go install github.com/ymmt2005/goint/cmd/goint@latest
```

| Command | What it does |
|---|---|
| `goint check` | Checks everything that a [`goint.yaml`](https://ymmt2005.github.io/goint/goint-yaml.html) lists: models with their invariants and temporal properties. The mutants in the specs must break them. **Use this for every spec that you keep** |
| `goint verify` | Visits every state of one model, and shows the shortest way to a violation. For a quick question, or a new spec |
| `goint run`, `goint test` | Random runs, and the tests in a spec |
| `goint generate` | Test data from a spec, for code in any language |
| `goint typecheck` | Looks for mistakes in syntax, names, types, effects and the form of mutants, for editors and hooks |

For more than a toy, see [examples/oauth](examples/oauth), models of OAuth 2.1 and OpenID Connect with an attacker, and two that test
Go code against a spec: [examples/login](examples/login), a small server, and [examples/oauth/codeflow](examples/oauth/codeflow), an OAuth server and its client, with an attacker.

## Use goint from Go

Import [`github.com/ymmt2005/goint`](example_test.go) to check a Quint spec in your process.
Pass the invariants, observations and temporal properties you want to check to `Load`.
For example, to check the traffic light in the [runnable example](example_test.go) from a file:

```go
m, err := goint.Load(goint.Spec{File: "light.qnt", Invariants: []string{"known"}})
if err != nil {
    return err
}
r, err := m.Check(ctx, goint.CheckOptions{})
if err != nil {
    return err
}
for _, v := range r.Violations {
    fmt.Println(v.Property, "failed after", len(v.Trace.States)-1, "steps")
}
for _, e := range r.Errors {
    fmt.Println(e.Property, e)
}
if !r.FullyChecked() {
    fmt.Println("Check incomplete", r.Limit, r.Undecided, r.UncheckedFairness)
}
```

`r.Complete` tells you whether the search visited every reachable state. A temporal property can still fail to evaluate.
`r.FullyChecked()` also checks for evaluation errors, undecided properties and unfinished fairness checks.
Even when it returns true, inspect `r.Violations`, `r.Observed` and `r.Unfair` for the outcomes.

Use `m.Simulate` for random runs or `m.Next` to choose each step yourself.
Zero `MaxSteps` means unlimited depth for `Check` and only initial states for `Simulate`.
For Go tests that follow histories generated by the command, see [`mbt`](mbt).

## Benchmark

`goint verify` against `quint verify --backend=tlc`, which also visits every state. Quint 0.35.1 on Linux (WSL 2) with 16 CPUs of an
Intel Core Ultra 9 285, median of 3 runs:

🔵 goint, 🟠 Quint with TLC, 🟣 the same with at most 512 MB of heap for each Java program. Lower is better. The number of states grows from left to right, but not to scale:

```mermaid
---
config:
  themeVariables:
    xyChart:
      backgroundColor: "transparent"
      plotColorPalette: "#338ced, #e76624, #7a4fd8"
  xyChart:
    width: 700
    height: 320
---
xychart-beta
    title "Time"
    x-axis "States of the model" ["5,208", "50,816", "296,448", "1,745,408"]
    y-axis "Seconds" 0 --> 20
    line "goint" [0.02, 0.05, 0.2, 1.6]
    line "Quint with TLC" [3.7, 3.7, 4.3, 8.6]
    line "Quint with TLC, small heap" [3.6, 3.8, 5.5, 19]
```

```mermaid
---
config:
  themeVariables:
    xyChart:
      backgroundColor: "transparent"
      plotColorPalette: "#338ced, #e76624, #7a4fd8"
  xyChart:
    width: 700
    height: 320
---
xychart-beta
    title "Peak memory"
    x-axis "States of the model" ["5,208", "50,816", "296,448", "1,745,408"]
    y-axis "MB" 0 --> 4000
    line "goint" [21, 41, 85, 186]
    line "Quint with TLC" [792, 915, 2584, 3763]
    line "Quint with TLC, small heap" [735, 857, 900, 967]
```

The models of these charts are our choice, so here are some that are not: **of the 77 examples in Quint's own repository, both tools visit all states of 25, and find the same number each
time. goint takes 7.7 s for all of them, and Quint with TLC 141 s, much of it to start Java.** Most of the others have no end, or are libraries.

[Temporal properties](https://ymmt2005.github.io/goint/temporal.html) are harder than invariants: here, that each process that waits for a lock gets it at some time, if the lock is fair.
🔵 goint, 🟠 Quint with TLC:

```mermaid
---
config:
  themeVariables:
    xyChart:
      backgroundColor: "transparent"
      plotColorPalette: "#338ced, #e76624"
  xyChart:
    width: 700
    height: 320
---
xychart-beta
    title "Time for a temporal property"
    x-axis "Processes that share a lock" ["6", "8", "10", "12"]
    y-axis "Seconds" 0 --> 120
    line "goint" [0.01, 0.04, 0.15, 0.9]
    line "Quint with TLC" [3.7, 4.4, 21, 120]
```

With 12 processes, TLC had no answer after two minutes, and we stopped it. goint needs 0.9 s, and 5 s for 14 processes. This model, too, is our choice. The difference is in properties with many
`strongFair` or `leadsTo`. With only `weakFair`, both are fast: with 64 fair actions and 65,536 states, the search takes each of them about a second.

[benchmark](benchmark) has all numbers, how they were measured, and how to repeat them.

The more models a project has, the more it matters: `goint check` runs all checks of `examples/oauth` in 0.5 s on this machine, in one process. With Quint, each of them
is a run of its own, and takes at least 3 to 4 s.

## Why goint is faster and smaller

Because it does less. `quint verify --backend=tlc` joins three mature programs: Quint reads the spec, Apalache translates it to TLA+, and TLC checks it. Each of them can do much
that goint cannot. goint has a single job, which is to visit the states of a Quint spec. So it can take a shorter way.

**Faster:**

- **No start, no translation.** One process reads the spec and begins to search. With Quint, about 3 seconds pass before the search of even the smallest model. For small
  models, this is nearly all of the difference.
- **Compiled for this spec.** goint settles names and types first, and then builds the spec out of Go functions, while TLC interprets TLA+. In `two_phase_8`, TLC itself reports a
  search of about 4 seconds, and goint one of 1.5.
- **Nothing twice.** goint computes a constant only once, remembers the results of definitions, and skips the parts of a step that depend only on values that it has seen together
  before. How much this saves depends on the spec.
- **Workers do not wait for each other.** Each CPU collects new states on its own. Now and then, goint sorts them, and compares them with the known ones in one pass.

**Smaller:**

- **Each value is stored once.** A state is then only a short row of numbers. In `two_phase_8`, a map, two sets and a phase become 33 bits.
- **Rows share what they have in common.** Sorted rows begin alike, so goint keeps them as tries, in a form without any pointers
  ([LOUDS](https://doi.org/10.1109/SFCS.1989.63533)):

  ```
  rows        trie
  0 3 12      0 ─┬─ 3 ─┬─ 12
  0 3 13         │     └─ 13
  0 4 12         └─ 4 ─── 12
  1 3 12      1 ─── 3 ─── 12
  ```

  **A state of the benchmark takes about 2 bytes.** TLC keeps a fingerprint of 8 bytes for each, which is a hash. goint keeps the whole state.
- **No notes for the way back.** goint does not store how it found a state. If there is a violation, it runs the steps backwards to find the shortest way.

Most of the memory in the charts is not for the states, but for the values and the work of 16 CPUs.

**Temporal properties:**

- **Strong fairness does not multiply.** `strongFair` leaves two cases for each action: it is possible only finitely often, or it is taken again and again. TLC writes out all combinations, so 20 such actions make a
  million cases, and with 24, it ran out of memory. goint keeps them as conditions on a loop, and looks at all of them together: 1000 take 0.1 s.
- **The property gets smaller before the search.** A temporal operator can double the number of states to look at. goint first takes the property apart and simplifies it, and many operators then double nothing.
- **The answer is checked all the same.** The time in the chart includes the check of [the proof behind each `[ok]`](#can-you-trust-an-ok). [How it works](docs/temporal.md).

**What this costs:** all states must fit into memory, while TLC can use the disk. And goint is at its best if there are many states at each step from the start. It gains less if
a model needs tens of thousands of steps in a row, with few states at each. Many `p leadsTo q` as assumptions are still hard: goint can take 16 in our small model, and TLC 5.
[The design](docs/design.md#states-in-little-memory) says what else was tried, and what it costs.

## What if goint is not enough?

| You need | Use |
|---|---|
| Symbolic checking, such as for integers without a bound | `quint verify --backend=apalache` |
| A proof with an inductive invariant | `quint verify --backend=apalache` or `--backend=veil` |
| A model that reaches the limit of 4 GB | `goint verify --max-memory=16`, or whatever your machine has |
| A model that does not fit even then, such as one with a long log in its state | `quint verify --backend=tlc`, which can use the disk |
| TLA+ as output | `quint compile --target=tlaplus` |

All of this works on the same files, so you need not choose.

## Can you trust an `[ok]`?

A checker that misses a mistake is worse than none, and nobody sees that it did. This is what stands behind an `[ok]` of `goint check` and `goint verify`. That of `goint run` only says that random runs found nothing.

- **No state gets lost to a hash.** goint compares states in full. For many models, the tests also compare the number of states with TLC. If a limit ends the search early, goint says so, and never `[ok]`.
- **A temporal property needs a proof.** The search for it is fast and complicated, so goint does not believe it. A small, separate checker looks at each step of the proof, while goint runs. Another one looks at each violation before you see it.
- **The rules for these proofs are right.** [Lean](https://lean-lang.org), a proof assistant, has checked [the theorem](proofs) that a property holds if the checker accepts a proof of it. But this is about a checker written in Lean, and not about the
  Go code. So a test gives thousands of proofs to both, right and wrong ones, and they must agree at every step.
- **The meaning of a spec is compared with Quint.** Lean says nothing about whether goint reads your spec correctly. For this, there are the tests of the next section, and, only in the tests, a second, simple evaluator that must agree with the fast one.

You can repeat all of this: `go test ./...` runs the tests, and [this is how to run Lean](proofs/README.md#working-on-the-proofs). [The design](docs/design.md#how-goint-itself-is-tested) has more about the tests, and [this document](docs/temporal.md#the-checks) says what is still to be trusted for a temporal property.

## Does it give the same results as Quint?

The [conformance suite](internal/conformance) compares goint with Quint 0.35.1: expressions in `quint repl` and in TLC, small specs
for the parser, the type checker and the effect checker, calls of `quint verify` with TLC, of `quint run` and of `quint test`,
all examples of Quint with `quint run` and `quint test`, and the OAuth example. A generator adds thousands of random specs for nearly every
construct of the language: texts for the parser, specs with one small change, expressions, tests, and state machines for TLC.
`go test ./...` runs goint on all of them and compares it with the recorded results. To record them again with your own Quint:

```
go run ./internal/conformance/gen -quint path/to/quint
```

goint gives the same results, except for the cases in [docs/differences.md](docs/differences.md). The most common ones are mistakes that TLC does not
report, such as a missing key of a map, and expressions for which `quint run` and `quint verify` themselves differ, such as `-7 / 2`, or
a `fold` over a set whose result depends on the order. If you find a
difference that is not in the list, please report it.

goint is young. [The design](docs/design.md#what-is-open) says what is still open.

## License

[Apache License 2.0](LICENSE)
