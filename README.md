# goint

[![Test](https://github.com/ymmt2005/goint/actions/workflows/test.yaml/badge.svg)](https://github.com/ymmt2005/goint/actions/workflows/test.yaml)

goint checks [Quint](https://quint.sh) specs. It is written in Go, and is a single program without Node.js, Java or downloads at run time.

It reads the same `.qnt` files as Quint, and visits every state that a spec can reach, as `quint verify --backend=tlc` does. The editor
plugins and the other tools of Quint still work on your specs.

It can also test real code against a spec: directly in Go tests, and through JSON files in any other language.

goint is young. [PLAN.md](PLAN.md) says what is done and what comes next.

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

`goint verify` takes the flags of `quint verify --backend=tlc` that say what to check, such as `--main`, `--invariant` and `--observation`. It has
none for Java, servers or the amount of output. Its exit code tells a violation from a mistake in the spec. `goint verify --help` has the details.

`goint run` is for specs with too many states: it goes random ways, and checks the invariants there. It takes the flags of `quint run` that say what
to check. `goint test` runs the tests of a spec, which are the definitions with a name that ends with `Test`. It takes the flags of `quint test`, and shows each
step of a test that fails. Both show the messages of `q::debug`.

`goint typecheck` only looks for mistakes in the files that it gets, for an editor, a hook or a library. It prints nothing if there are none.

With `--out-itf trace.json`, `verify`, `run` and `test` write their traces in the [Informal Trace Format](https://apalache-mc.org/docs/adr/015adr-trace.html) of Apalache, for other tools.

## Checking a whole project

A `goint.yaml` lists the models of a directory, the variants that must fail, and mutants. A mutant changes one rule of a spec, and names the
invariant that has to notice. With the step of the counter corrected to `n < 2`:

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

`goint check` runs all of it. It also fails if no variant or mutant breaks an invariant, since that one could hold for no good reason, and if
the list lacks a model. `goint check ./...` runs all lists of a repository, and also finds `.qnt` files that nothing uses. [goint.schema.json](goint.schema.json) explains every key, and [examples/oauth](examples/oauth) is a larger example:
models of OAuth 2.1 and OpenID Connect with an attacker.

## Testing code against a spec

A checked design says nothing about the code. The package `mbt` compares the two in a Go test. A module of the spec gives *histories*: runs with the state after each step, which together have every
kind of step that the spec tells apart. The test makes each step happen in the code:

```go
func TestHistories(t *testing.T) {
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "login.qnt", Module: "login_histories"}) {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			d := newDriver()
			h.Replay(t, func(n int) error { return d.step(h.States[n].Did.Step) }, d.compare)
		})
	}
}
```

If the code differs, the test shows the last steps. Here, the server forgot to save the number of wrong entries:

```
state 5: the server has {Did:{Step:guess Answer:wrong} Code:{State:Open Wrong:0} Sent:2 Uses:0}, want {Did:{Step:guess Answer:wrong} Code:{State:Open Wrong:1} Sent:2 Uses:0}
The spec up to there, with what each step changed:
  0: code = {"state": "Open", "wrong": 0}, did = {"answer": "", "step": "init"}, sent = 1, uses = 0
  1: code = {"state": "Expired", "wrong": 0}, did = {"answer": "", "step": "expire"}
  2: did = {"answer": "expired", "step": "guess"}
  3: did = {"answer": "expired", "step": "last"}
  4: code = {"state": "Open", "wrong": 0}, did = {"answer": "", "step": "send"}, sent = 2
  5: code = {"state": "Open", "wrong": 1}, did = {"answer": "wrong", "step": "guess"}
```

For code that only decides something, a module gives *cases*: inputs with their answers. [examples/login](examples/login) has both kinds, with a small server.

This test runs the spec itself, so there is nothing to generate. For tests in any other language, `goint generate` writes the same data as JSON, and `goint generate -check` says in CI whether the files
are up to date. [docs/data-files.md](docs/data-files.md) describes the format. A Go test can read such a file, too, if the spec is not in its Go module.

## Benchmark

`goint verify` against `quint verify --backend=tlc`, which translates a spec with Apalache and then runs TLC. Quint 0.35.1 on Linux (WSL 2) with 16 CPUs of an
Intel Core Ultra 9 285, median of 3 runs:

| Model | States | | Time | CPU time | Memory |
|---|--:|---|--:|--:|--:|
| `code_flow_design` | 5208 | goint | 0.02 s | 0.2 s | 68 MB |
| `code_flow_design` | 5208 | Quint with TLC | 3.7 s | 6.0 s | 731 MB |
| `code_flow_design` | 5208 | the same with a small heap | 3.7 s | 6.0 s | 641 MB |
| `two_phase_6` | 50816 | goint | 0.06 s | 0.7 s | 96 MB |
| `two_phase_6` | 50816 | Quint with TLC | 3.8 s | 8.0 s | 901 MB |
| `two_phase_6` | 50816 | the same with a small heap | 3.8 s | 7.0 s | 856 MB |
| `two_phase_7` | 296448 | goint | 0.4 s | 4.2 s | 262 MB |
| `two_phase_7` | 296448 | Quint with TLC | 4.4 s | 14 s | 2361 MB |
| `two_phase_7` | 296448 | the same with a small heap | 5.8 s | 14 s | 907 MB |
| `two_phase_8` | 1745408 | goint | 2.2 s | 29 s | 642 MB |
| `two_phase_8` | 1745408 | Quint with TLC | 8.2 s | 53 s | 3866 MB |
| `two_phase_8` | 1745408 | the same with a small heap | 19 s | 60 s | 958 MB |

- CPU time and memory are the sums over all processes that a command starts, and memory is the peak. On Linux, the CPU time of Quint is up to a
  second too low for each of its three processes.
- `code_flow_design` is one of the OAuth models. `two_phase_N` is [two-phase commit](benchmark/two_phase.qnt) with N resource managers, with
  the same states as Lamport's TLA+ specification.
- Java takes the memory that it may, and Quint allows TLC 8 GB. So the last row of each model limits the heaps of TLC and Apalache to 512 MB each.
- Most of the time for a small model is the start of Quint and Java, and the translation. The larger a model is, the smaller the difference gets.
- goint keeps all states in memory, up to a limit of 4 GB that you can change. TLC also uses the disk, so it can check models that are too large for goint.
- This says nothing about Apalache's own symbolic checking, which goint does not replace.

`goint check` runs all 62 checks of `examples/oauth` in 0.7 s on this machine. With Quint, each of them is a run of its own.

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
