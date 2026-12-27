# Random runs and spec tests

`goint verify` is the strongest check, since it sees every state.
Two other commands help where it cannot go, or while you write a spec.

| Command | What it does | Use it |
|---|---|---|
| `goint verify` | Visits every state | Whenever it ends in reasonable time |
| `goint run` | Goes random ways through the states | If there are too many states, or for a quick look |
| `goint test` | Runs the tests in the spec | For one certain order of steps, and for pure functions |

## Random runs

`goint run` starts at `init`, takes random steps, and checks the same invariants as `goint verify`.
It does that 10,000 times, or as often as `--max-samples` says.
Here it goes through [a shop with 20 buyers](https://github.com/ymmt2005/goint/tree/main/manual/examples/large/shop.qnt), which has far too many states to visit all:

<!-- in large -->
```console
$ goint run shop.qnt --main=huge --max-steps=40 --max-samples=1000 --seed=1
[ok] No violation found (1000 samples, 7.9ms)
Checked invariants: neverOversold
Steps in a sample: 20 to 40, and 31.6 on average
Observed soldOut in 1000 samples
```

**This `[ok]` is weaker than that of `goint verify`.**
It only says that the random ways found nothing.

If goint finds a violation, it prints a `--seed`.
With that number, you get the same run again.
It is only that one run, unless you also give `--max-samples`, as above.

`--max-steps` is how long a way can be, and 20 if you say nothing.
Raise it if the interesting things happen late.
The last lines of the output say how often a sample reached each observation, which shows whether the ways go far enough.

## Tests in a spec

A test is a `run` with a name that ends with `Test`.
It says which steps happen, and what must be true then.
These two are in the module `tickets` of [Your first check](first-check.md), after its last line:

```quint
{{#include ../examples/tickets/tickets.qnt:tests}}
```

- `.then(A)` takes the step `A`. If that is not possible, the test fails.
- `.expect(P)` checks `P` in the state after the last step.
- `.fail()` wants the last step to be impossible. Sold out is sold out.

<!-- in tickets -->
```console
$ goint test tickets.qnt
ok      lastSeatTest (1 sample)
ok      tooLateTest (1 sample)

[ok] 2 tests passed (2 samples, 1.6ms)
```

If a test uses `nondet`, goint runs it 10,000 times with other choices.
`--match` runs only the tests whose name matches a regular expression.

## Looking inside with `q::debug`

`q::debug("text", value)` gives the value back, and prints it on the way.
You can put it around any expression:

```quint
  action step = n' = q::debug("next", n + 1)
```

This runs the module `debugging` of [a file with small problems](https://github.com/ymmt2005/goint/tree/main/manual/examples/problems/problems.qnt):

<!-- in problems, exit code 1 -->
```console
$ goint run problems.qnt --main=debugging --seed=1
State 0
  n = 0

State 1
  debug: next 1
  n: 0 -> 1

State 2
  debug: next 2
  n: 1 -> 2

State 3
  debug: next 3
  n: 2 -> 3

State 3 in full
  n = 3

[violation] small: false after 3 steps (1 sample, 200µs)
Repeat it with --seed=0x1
```

`goint run` and `goint test` show the messages of one run: the one that fails, or else the first one.
`goint verify` shows none, since it visits the states in no order that would make sense to read.
