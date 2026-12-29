# Differences from Quint

goint follows Quint 0.35.1, and `quint verify --backend=tlc` for models.
This page has the differences that you could meet.
The [full list](https://github.com/ymmt2005/goint/blob/main/docs/differences.md) has every known one, with a small spec that shows it.
goint is compared with Quint on all of them by its tests.

If you find a difference that is in neither list, please [report it](https://github.com/ymmt2005/goint/issues).

## What goint does not have

- [Some forms](https://github.com/ymmt2005/goint/blob/main/docs/temporal.md#what-goint-refuses) of temporal properties that TLC or the manual of Quint refuses, too, or that are easy to misread.
- Inductive invariants, `--inductive-invariant`.
- `allLists` and `apalache::generate`.
- Flags about Java, servers, proofs and the amount of output.

## Calls that check nothing

Quint says `[ok]` in these cases, and goint refuses them or warns:

| Case | goint |
|---|---|
| The module has no invariant, or `--invariant` is empty | An error. `--no-invariant` accepts that |
| `init` allows no state | An error |
| `step` is never possible | A warning |
| No state reaches an observation | A warning |
| `--max-steps` ends the search | `[incomplete]`. TLC ignores this flag |

## Values

- **Division of negative numbers rounds down**, as in TLC: `-7 / 2` is `-4`, and `-7 % 3` is `2`.
  `quint run` rounds towards zero.
- **`fold` over a set goes in sorted order.**
  Quint leaves the order open, so `quint run`, TLC and goint can give different results if the order matters.
  Use an operator for which it does not matter, such as a sum or a union, or a `nondet` to look at each choice.
- **A `Map` with several values for one key is an error.**
  Quint and TLC each take another one of them.
- **Mistakes count, also where they do not change the result.**
  goint reports a missing key of a map in cases in which TLC does not look at it.

## Temporal properties

- **Each property has its own answer.** Quint joins them, and does not say which one is false.
- goint warns if a property assumes a fairness that nothing can meet.
- `weakFair(A, Set(x, y))` is an error. Write a tuple, `(x, y)`, as the manual of Quint says: a set does not change if x and y exchange their values.
- A property without a temporal operator, such as `x == 0`, is an error. TLC checks it only in the first state.

## Random runs and tests

- The same `--seed` gives other choices.
- `goint run` and `goint test` show the messages of `q::debug` of one run only: the one that fails, or else the first one.
- An `assume` that is false is an error. `quint run` ignores it.
- `then`, `expect`, `reps` and `fail` are only for `goint test`, and not for a `step`.

## Actions

- A `nondet` must be in an action or a run, as the manual of Quint says.
  Quint accepts some in a `def` or a `val`.
- An operator cannot give an operator as its result.
- Only a `temporal` definition can use `enabled` or another `temporal` definition, as the manual of Quint says.
  Quint accepts them in an action or a `val`, too.
- Quint refuses some correct actions that goint accepts.
  So check a spec with `quint typecheck`, too, if you want to use it with both.

## Bugs of Quint

Some of the differences are bugs that goint does not repeat, such as a wrong value for a nested call of an operator with an operator as its argument.
goint has [notes about them](https://github.com/ymmt2005/goint/blob/main/docs/quint-issues.md).
