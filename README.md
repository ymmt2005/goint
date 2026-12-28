# goint

[![Test](https://github.com/ymmt2005/goint/actions/workflows/test.yaml/badge.svg)](https://github.com/ymmt2005/goint/actions/workflows/test.yaml)

goint checks [Quint](https://quint.sh) specs. It is written in Go, and is a single program without Node.js, Java or downloads at run time.

It reads the same `.qnt` files as Quint, and visits every state that a spec can reach, as `quint verify --backend=tlc` does. The editor
plugins and the other tools of Quint still work on your specs.

It can also test real code against a spec: directly in Go tests, and through JSON files in any other language.

**[The manual](https://ymmt2005.github.io/goint/)** explains how to install and use it. goint is young: [PLAN.md](PLAN.md) says what is done and what comes next.

## Getting started

The [releases](https://github.com/ymmt2005/goint/releases) have programs for Linux, macOS and Windows, on amd64 and arm64. Or with Go 1.27 or later:

```
go install github.com/ymmt2005/goint/cmd/goint@latest
```

`counter.qnt`:

```quint
module counter {
  var n: int
  action init = n' = 0
  action step = all { n < 4, n' = n + 1 }
  invariant small = n < 3
}
```

```
$ goint verify counter.qnt
State 0
  n = 0

State 1
  n: 0 -> 1

State 2
  n: 1 -> 2

State 3
  n: 2 -> 3

State 3 in full
  n = 3

[violation] small: false after 3 steps

Found a violation (4 states, up to 3 steps, 500µs)
```

A `goint.yaml` lists the models of a project, and mutants. A mutant puts a mistake into a spec, and names the invariant that has to notice.
With the step of the counter corrected to `n < 2`:

```yaml
models:
  - module: counter
    mutants:
      - name: the counter does not stop
        breaks: small
        old: n < 2,
        new: n < 9,
```

```
$ goint check
[ok] counter: holds (3 states)
[ok] counter: mutant "the counter does not stop" breaks small (4 states)
2 of 2 checks came out as they must
```

From here:

- [Your first check](https://ymmt2005.github.io/goint/first-check.html) finds and fixes a mistake in a small ticket shop.
- [Moving from Quint](https://ymmt2005.github.io/goint/moving-from-quint.html) has the commands that take the place of Quint's.
- [Testing Go code](https://ymmt2005.github.io/goint/go.html) and [code in other languages](https://ymmt2005.github.io/goint/other-languages.html) against a spec.
- [examples/oauth](examples/oauth) has models of OAuth 2.1 and OpenID Connect with an attacker, and [examples/login](examples/login) a small server that is tested against its spec.

## Benchmark

`goint verify` against `quint verify --backend=tlc`, which translates a spec with Apalache and then runs TLC. Quint 0.35.1 on Linux (WSL 2) with 16 CPUs of an
Intel Core Ultra 9 285, median of 3 runs:

🔵 goint, 🟠 Quint with TLC, 🟣 the same with a small heap (see below). Lower is better. The number of states grows from left to right, but not to scale:

```mermaid
---
config:
  themeVariables:
    xyChart:
      plotColorPalette: "#338ced, #e76624, #7a4fd8"
  xyChart:
    width: 700
    height: 320
---
xychart-beta
    title "Time"
    x-axis "States of the model" ["5,208", "50,816", "296,448", "1,745,408"]
    y-axis "Seconds" 0 --> 20
    line "goint" [0.02, 0.05, 0.2, 1.5]
    line "Quint with TLC" [3.6, 3.7, 4.4, 8.1]
    line "Quint with TLC, small heap" [3.6, 3.8, 5.6, 19]
```

```mermaid
---
config:
  themeVariables:
    xyChart:
      plotColorPalette: "#338ced, #e76624, #7a4fd8"
  xyChart:
    width: 700
    height: 320
---
xychart-beta
    title "Peak memory"
    x-axis "States of the model" ["5,208", "50,816", "296,448", "1,745,408"]
    y-axis "MB" 0 --> 4000
    line "goint" [20, 40, 75, 169]
    line "Quint with TLC" [868, 914, 2544, 3982]
    line "Quint with TLC, small heap" [768, 870, 893, 952]
```

The same in numbers:

| Model | States | | Time | CPU time | Memory |
|---|--:|---|--:|--:|--:|
| `code_flow_design` | 5208 | goint | 0.02 s | 0.1 s | 20 MB |
| `code_flow_design` | 5208 | Quint with TLC | 3.6 s | 6.0 s | 868 MB |
| `code_flow_design` | 5208 | the same with a small heap | 3.6 s | 5.0 s | 768 MB |
| `two_phase_6` | 50816 | goint | 0.05 s | 0.4 s | 40 MB |
| `two_phase_6` | 50816 | Quint with TLC | 3.7 s | 8.0 s | 914 MB |
| `two_phase_6` | 50816 | the same with a small heap | 3.8 s | 7.0 s | 870 MB |
| `two_phase_7` | 296448 | goint | 0.2 s | 2.9 s | 75 MB |
| `two_phase_7` | 296448 | Quint with TLC | 4.4 s | 14 s | 2544 MB |
| `two_phase_7` | 296448 | the same with a small heap | 5.6 s | 13 s | 893 MB |
| `two_phase_8` | 1745408 | goint | 1.5 s | 20 s | 169 MB |
| `two_phase_8` | 1745408 | Quint with TLC | 8.1 s | 53 s | 3982 MB |
| `two_phase_8` | 1745408 | the same with a small heap | 19 s | 61 s | 952 MB |

- CPU time and memory are the sums over all processes that a command starts, and memory is the peak. On Linux, the CPU time of Quint is up to a
  second too low for each of its three processes.
- `code_flow_design` is one of the OAuth models. `two_phase_N` is [two-phase commit](benchmark/two_phase.qnt) with N resource managers, with
  the same states as Lamport's TLA+ specification.
- Java takes the memory that it may, and Quint allows TLC 8 GB. So the last row of each model limits the heaps of TLC and Apalache to 512 MB each.
- Most of the time for a small model is the start of Quint and Java, and the translation. The larger a model is, the smaller the difference gets.
- goint keeps all states in memory, up to a limit of 4 GB that you can change. TLC also uses the disk, so it can check models that are too large for goint.
- This says nothing about Apalache's own symbolic checking, which goint does not replace.

`goint check` runs all 62 checks of `examples/oauth` in 0.5 s on this machine. With Quint, each of them is a run of its own.

To repeat it on Linux or macOS, with Quint, Java, `ps` and a clone of this repository:

```
quint verify --backend=tlc benchmark/two_phase.qnt --main=two_phase_6   # only once, since Quint downloads Apalache now
go run ./benchmark
```

It fails if goint and TLC do not find the same number of states.

## Does it give the same results as Quint?

The [conformance suite](internal/conformance) compares goint with Quint 0.35.1: 240 expressions in `quint repl` and in TLC, about 700 small specs
for the parser, the type checker and the effect checker, 77 calls of `quint verify` with TLC, 103 calls of `quint run`, 499 tests
with `quint test`, 308 of them from the examples of Quint, all 77 examples with `quint run`, and the 66 results of the OAuth example. A generator adds random specs for nearly every
construct of the language: 5,000 texts for the parser, 4,000 specs with one small change, 12,000 expressions, 300 tests, and 46 state machines for TLC.
`go test ./...` runs goint on all of them and compares it with the recorded results. To record them again with your own Quint:

```
go run ./internal/conformance/gen -quint path/to/quint
```

goint gives the same results, except for the cases in [docs/differences.md](docs/differences.md). The most common ones are mistakes that TLC does not
report, such as a missing key of a map, and expressions for which `quint run` and `quint verify` themselves differ, such as `-7 / 2`, or
a `fold` over a set whose result depends on the order. If you find a
difference that is not in the list, please report it.

## What goint does not do

- Symbolic checking, and proofs. `quint verify --backend=apalache` works on the same files.
- Temporal properties, and inductive invariants.
- TLA+, as input or output.

## License

[Apache License 2.0](LICENSE)
