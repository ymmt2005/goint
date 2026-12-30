# Benchmark

This compares `goint verify` with `quint verify --backend=tlc`, which translates a spec with Apalache and then runs TLC. Both visit every state.

Quint 0.35.1 on Linux (WSL 2) with 16 CPUs of an Intel Core Ultra 9 285.

## Models of growing size

Median of 3 runs. These are the numbers of the charts in the [README](../README.md#benchmark):

| Model | States | | Time | CPU time | Memory |
|---|--:|---|--:|--:|--:|
| `code_flow_design` | 5208 | goint | 0.02 s | 0.1 s | 21 MB |
| `code_flow_design` | 5208 | Quint with TLC | 3.7 s | 7.0 s | 792 MB |
| `code_flow_design` | 5208 | the same with a small heap | 3.6 s | 5.0 s | 735 MB |
| `two_phase_6` | 50816 | goint | 0.05 s | 0.4 s | 41 MB |
| `two_phase_6` | 50816 | Quint with TLC | 3.7 s | 7.0 s | 915 MB |
| `two_phase_6` | 50816 | the same with a small heap | 3.8 s | 7.0 s | 857 MB |
| `two_phase_7` | 296448 | goint | 0.2 s | 2.9 s | 85 MB |
| `two_phase_7` | 296448 | Quint with TLC | 4.3 s | 14 s | 2584 MB |
| `two_phase_7` | 296448 | the same with a small heap | 5.5 s | 13 s | 900 MB |
| `two_phase_8` | 1745408 | goint | 1.6 s | 21 s | 186 MB |
| `two_phase_8` | 1745408 | Quint with TLC | 8.6 s | 60 s | 3763 MB |
| `two_phase_8` | 1745408 | the same with a small heap | 19 s | 64 s | 967 MB |

- CPU time and memory are the sums over all processes that a command starts, and memory is the peak. That of goint varies from run to run, by up to a third for the largest model. On Linux, the CPU time of Quint is up to a
  second too low for each of its three processes.
- `code_flow_design` is one of the [OAuth models](../examples/oauth). `two_phase_N` is [two-phase commit](two_phase.qnt) with N resource managers, with
  the same states as Lamport's TLA+ specification.
- Java takes the memory that it may, and Quint allows TLC 8 GB. So the last row of each model limits the heaps of TLC and Apalache to 512 MB each.
- Most of the time for a small model is the start of Quint and Java, and the translation. The larger a model is, the smaller the difference gets.
- goint keeps all states in memory, up to a limit of 4 GB that you can change. TLC needs more memory for most models, but it can also use the disk, so it can check some that are too large for goint.
- This says nothing about Apalache's own symbolic checking, which goint does not replace.

To repeat it on Linux or macOS, with Quint, Java, `ps` and a clone of this repository:

```
quint verify --backend=tlc benchmark/two_phase.qnt --main=two_phase_6   # only once, since Quint downloads Apalache now
go run ./benchmark
```

It fails if goint and TLC do not find the same number of states.

## Temporal properties

The models are in [temporal.qnt](temporal.qnt). The times are for the search only, as each tool reports them: goint in the median of 3 to 5 runs, and TLC in whole seconds. Quint needs about 3 seconds more for the whole run, and goint a few milliseconds. TLC had two minutes for each.

| Model | Property | States | goint | TLC |
|---|---|--:|--:|--:|
| `lock6` | With fairness, each of 6 processes that waits gets the lock | 256 | 7 ms | < 1 s |
| `lock8` | | 1280 | 35 ms | 1 s |
| `lock10` | | 6144 | 0.1 s | 17 s |
| `lock12` | | 28672 | 0.8 s | no answer |
| `lock14` | | 131072 | 5.2 s | no answer |
| `crash4` | If those of 4 processes that never crash are fair, the token goes on, or one has crashed | 20 | 2 ms | < 1 s |
| `crash8` | | 72 | 2 ms | 23 s |
| `crash12` | | 156 | 3 ms | no answer |
| `crash300` | | 90300 | 4.2 s | not tried |
| `grid8` | 32 actions, all of them fair, take 4 processes round and round | 4096 | 57 ms | < 1 s |
| `grid16` | The same with 64 actions | 65536 | 1.1 s | 1 s |
| `grid100` | 200 actions and 2 processes | 10000 | 0.3 s | < 1 s |

The limits of both are easier to see in the model `ring` of 100 states, or 1000 for the largest one, with N assumptions in the property:

| Property | goint | TLC |
|---|---|---|
| `weak` | 1000 in 0.1 s | 1000 in less than 1 s |
| `strong` | 1000 in 0.1 s | 22 in 11 s. 24 run out of memory, and 38 are too large |
| `leads` | 16. More are too large | 5 in 9 s. No answer for 6 |

The chart in the [README](../README.md#benchmark) has the time of the whole commands for `lock`, in the median of 3 to 5 runs:

| Model | goint | Quint with TLC |
|---|--:|--:|
| `lock6` | 0.01 s | 3.7 s |
| `lock8` | 0.04 s | 4.4 s |
| `lock10` | 0.15 s | 21 s |
| `lock12` | 0.9 s | more than 120 s |

To repeat one of them:

```
goint verify benchmark/temporal.qnt --main=lock10 --temporal=served
quint verify --backend=tlc benchmark/temporal.qnt --main=lock10 --temporal=served
```

## The examples of Quint

All 77 [examples in the repository of Quint](../internal/conformance/testdata/quint-examples), with the flags of Quint's own script. **Both visit all states of 25 of them, and find the same number each
time: goint in 7.7 s, and Quint with TLC in 141 s.** Most of them are small, so with Quint it is mostly the start of Java that takes the time. This table also has those that only one of the two can check:

| Example | States | goint | Quint with TLC |
|---|--:|--:|--:|
| `classic/distributed/DiningPhilosophers/DiningPhilosophers5.qnt` | 352 | 4 ms | 3.4 s |
| `classic/distributed/ReliableBroadcast/reliablebc.qnt` | 111 | 4 ms | 3.5 s |
| `classic/distributed/TeachingConcurrency/mutex.qnt` | 8 | 3 ms | 3.3 s |
| `classic/distributed/TeachingConcurrency/teaching.qnt` | 7216823 | 5.8 s | 17 s |
| `classic/distributed/TwoLayeredCache/two_layered_cache.qnt` | 98287 | 0.2 s | 5.1 s |
| `classic/distributed/TwoPhaseCommit/two_phase_commit.qnt` | 288 | 5 ms | 3.5 s |
| `classic/distributed/ewd426/ewd426.qnt` | 117649 | 83 ms | 3.6 s |
| `classic/distributed/ewd426/ewd426_3.qnt` | 729 | 6 ms | 3.3 s |
| `classic/distributed/ewd426/ewd426_4.qnt` | 1024 | 6 ms | 3.5 s |
| `classic/distributed/ewd840/ewd840.qnt` | 302 | 4 ms | 3.4 s |
| `classic/sequential/BinSearch/BinSearch.qnt` | 5 | 3 ms | 3.4 s |
| `cosmos/ics23/ics23.qnt` | 1331640 | 1.5 s | 46 s |
| `games/mafia_werewolf/play_mafia.qnt` | 42 | 5 ms | an error |
| `games/rock_paper_scissors/play_rock_paper_scissors.qnt` | 19 | 2 ms | 3.3 s |
| `games/secret-santa/secret_santa.qnt` | 2560 | 7 ms | 3.7 s |
| `games/tictactoe/tictactoe.qnt` | 871 | 10 ms | 3.7 s |
| `language-features/booleans.qnt` | 2 | 2 ms | 3.1 s |
| `language-features/generate.qnt` | 1 | an error | 3.1 s |
| `language-features/importFrom.qnt` | 1 | 2 ms | an error |
| `language-features/imports.qnt` | 1 | 2 ms | 3.1 s |
| `language-features/instancesFrom.qnt` | 1 | 2 ms | an error |
| `language-features/records.qnt` | 2 | 2 ms | 3.2 s |
| `language-features/strongFairness.qnt` | 4 | 2 ms | 3.2 s |
| `language-features/tuples.qnt` | 2 | 2 ms | 3.2 s |
| `language-features/weakFairness.qnt` | 2 | 2 ms | 3.1 s |
| `puzzles/prisoners/prisoners.qnt` | 70 | 2 ms | 3.3 s |
| `puzzles/river/river.qnt` | 20 | 3 ms | 3.2 s |
| `tutorials/hello.qnt` | 3 | 2 ms | 3.1 s |
| `tutorials/repl/kettle.qnt` | 163 | 3 ms | 3.2 s |
| `verification/defaultOpNames.qnt` | 1 | 1 ms | an error |

Each command ran once, and could use 8 GB and two minutes. `generate.qnt` needs `apalache::generate`, which stands for any set of integers. Only
Apalache can check that. TLC takes the empty set in its place, without a word, so its result says nothing. Quint cannot translate `play_mafia.qnt` for TLC, and TLC refuses the
others, because they have no variables.

**Neither visits all states of some others.** In most of them, a number or a list grows without end, and the others have far too many states. For some, one of the two stops with an error at once. The
benchmark leaves them out, after neither came to an end within 20 seconds:

- `classic/distributed`: `Bakery`, `ConsensusAlg`, `KSetAgreementConsensus`, `LamportMutex`, `ReadersWriters`
- `cosmos`: `bankTest`, `ics20`, `TendermintModels`
- `cosmwasm`: `vote`
- `cryptography`: `utxo`
- `language-features`: `counters`, `instances`, `lists`, `maps`, `nondetEx`, `option`, `sets`
- `solidity`: `erc20`, `gradualPonzi`, `simplePonzi`

**Both refuse the rest.** In most of them, the module that Quint would check does not exist, or has no `init` or no `step`. Such an example is often a library. `denomTrace` and `integers` have a mistake in a step. `clockSync6`, `Lightclient` and the `bank` of `ics20` choose from
all integers, and `coin` from those with 256 bits. For these, use Apalache.

To repeat it:

```
go run ./benchmark -examples
```

TLC needs some gigabytes for its files. If `/tmp` is small, let `TMPDIR` name a directory on a larger disk.

## Two versions of goint

A change of the search for [temporal properties](../docs/temporal.md) can make some of them much faster and others much slower. This compares goint with another build of it, such as one of `main`, with more than 2,000 properties in [suite.txt](suite.txt):

```
go run ./benchmark -against path/to/another/goint
```

Each one can take 2 seconds on one CPU. It shows which answers are lost or won, and what takes more than twice or less than half the time or memory. Twice means twice and another 50 ms or 32 MiB, since smaller differences can be chance. It fails if an answer is lost, if a property takes more than twice the time or memory, or if the computer was too busy to compare it. Both also count if goint only says that a property is too large. Whatever looks worse runs once more, alone, since another load of the computer can be the reason. Look at each of these: something else that is better does not make up for them.
