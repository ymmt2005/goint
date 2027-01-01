# Large models

The number of states grows quickly.
Each buyer in the shop is on one of three pages, so 4 buyers give up to 3<sup>4</sup> = 81 combinations, and 20 buyers more than 3 billion.

## When goint stops

goint stops at 100 million states or 4 GB of memory, whatever comes first.
`--max-states` and `--max-memory` change that, and 0 stands for no limit.
You can also limit the number of steps.
This is [a shop with 10 seats and 20 buyers](https://github.com/ymmt2005/goint/tree/main/manual/examples/large/shop.qnt):

<!-- in large, exit code 3 -->
```console
$ goint verify shop.qnt --main=huge --max-steps=4
[incomplete] The search stopped at --max-steps=4. No violation so far (10206 states, up to 4 steps, 10.4ms)
Checked invariants: neverOversold
Observations not reached so far: soldOut
```

**`[incomplete]` is not `[ok]`.**
goint found nothing so far, but it has not seen every state.
Or it has seen them all, and there was no memory left for a [temporal property](temporal.md#limits). Then it says which invariants and which other temporal properties hold.
The exit code is 3, and `goint check` counts it as a failure.

At `--max-states` or `--max-memory`, goint stops in the middle of a step.
Which states it has seen by then depends on chance.
So a violation in the last step may show in one run and not in the next, or with another way that is as short.
`--max-steps` does not have this effect.

## Make the model smaller

Most mistakes show with two or three of everything.
The shop needs two buyers and one seat to go wrong, and 20 buyers show nothing new.
So write the spec for any number, and check it with a small one:

```quint
module shop {
  const SEATS: int
  const BUYERS: Set[int]
  // ...
}

module small {
  import shop(SEATS = 2, BUYERS = 1.to(4)).*
}
```

<!-- in large -->
```console
$ goint verify shop.qnt --main=small
[ok] No violation found (81 states, up to 8 steps, 2.6ms)
Checked invariants: neverOversold
Reached observations: soldOut
```

If that is not enough, look for these:

- **Numbers that only grow**, such as a counter of all requests.
  Each value makes all states new. Stop at a limit, as in `all { sent < 3, ... }`, or leave the counter out.
- **Lists of what happened.** Use a set if the order does not matter, or keep only what a rule needs.
- **Too many values in a `nondet`.** Take one of each kind, such as `Set(0, 17, 18)` in place of `0.to(100)`.
- **Steps that nobody can see between.** If no other action can happen between two steps, make them one.
- **Two independent parts in one spec.** Their numbers of states multiply. Check each one alone.

## Look at a part

- **`goint run`** goes random ways through a model of any size. See [Random runs](run-and-test.md#random-runs).
- **`--max-steps`** sees every state up to some number of steps.
  Many mistakes need only a few.

## Histories for tests

`goint generate` also visits every state, to choose histories in which every two circumstances meet.
If the model is too large for that, it chooses from random runs, and warns. A Go test with `mbt.Spec` fails until you set `MaxStates`.
See [When the model is too large](histories.md#when-the-model-is-too-large).

## Memory

goint keeps all states in memory, and uses all processors.
How much it needs depends on the values of the variables more than on the number of states, since it keeps each different value once:

- If the variables have few different values, ten million states take a few hundred megabytes.
- If a variable is different in nearly every state, such as a map with an entry for each of many buyers, or a log that grows, ten million states can take several gigabytes.
  Two or three small variables need less than a large one with everything.

After a violation, goint looks for the way that leads to it. In a large model, this can take as long as the search before it, or a few times as long if the way has many thousands of steps.

If a model does not fit:

1. Raise the limit of 4 GB, as in `goint verify --max-memory=16`. Most models need less memory with goint than with TLC.
2. If it does not fit even then, such as one with a long log in its state, try `quint verify --backend=tlc`. TLC can put states on the disk.
