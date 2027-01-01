# Troubleshooting

The examples on this page are modules of [one small file](https://github.com/ymmt2005/goint/tree/main/manual/examples/problems/problems.qnt).

## The module has no invariant to check

<!-- in problems, exit code 2 -->
```console
$ goint verify problems.qnt --main=nothing
the module nothing has no invariant to check. --no-invariant accepts that
```

goint looks for definitions that start with `invariant`.
A `val` is none, but you can name one with `--invariant`.
If the invariants are in another module, import it without a prefix.

## Not checked by these names

<!-- in problems -->
```console
$ goint verify problems.qnt --main=hidden
[ok] No violation found (2 states, up to 1 step, 100µs)
Checked invariants: positive
[warning] Not checked by these names, since an import hides them or gives them a prefix: d::small
```

The module says `import design as d`, so the invariant has the name `d::small` here.
goint checks only invariants without a prefix, as Quint does.
Use `import design.*`, or add an invariant to the module itself: `invariant small = d::small`.

## The step is not possible in any state

<!-- in problems -->
```console
$ goint verify problems.qnt --main=stuck
[ok] No violation found (1 state, up to 0 steps, 1.2ms)
Checked invariants: small
[warning] No state reaches these observations: moved
[warning] The step is not possible in any state, so only the initial states were checked
```

The invariants hold, but only since nothing ever happens.
Often, two conditions in an `all` can never be true together.
Here, `n` starts at 0, and a step needs `n > 3`.

A smaller part of the spec can be stuck in the same way without a warning.
An observation for each interesting state finds that.

## Called 'get' with a non-existing key

<!-- in problems, exit code 2 -->
```console
$ goint verify problems.qnt --main=missing
State 0
  stock = Map("pen" -> 2)

[failure] problems.qnt:41:22: [QNT507] Called 'get' with a non-existing key. Key is "ink". Map has keys: Set("pen")
    in the property enough, after 0 steps

```

This is a mistake in the spec, so there is no answer, and the exit code is 2.
goint shows the way to the state, and the place in the file.
Look for the key with `stock.keys().contains("ink")` first.

TLC and `quint run` do not find every mistake like this, so a spec that worked with them can fail in goint.

## The search stopped at a limit

`[incomplete]` means that there are more states than `--max-states`, `--max-memory` or `--max-steps` allow.
With `--temporal`, a property can also need more memory than all states together. Then goint still says what it knows about the states, and the other properties still get their answers.
See [Large models](large-models.md).

## A set has too many elements

`[QNT501] 1.to(100000000) has too many elements` means that goint would have to list a huge set.
Take fewer values, such as one of each kind.
In a `nondet` of `goint run`, sets such as `Int` and `1.to(2^40)` are fine.

## The temporal property is too large

<!-- in problems, exit code 2 -->
```console
$ goint verify problems.qnt --main=large --temporal=steady
[failure] problems.qnt:49:21: [QNT501] A quantifier in a temporal property has more than 1000 elements, which is too much for goint
    in the property steady

No answer (2 states, up to 1 step, 1.4ms)
These hold: small
```

This is no mistake in the spec. There are limits for the number of elements in a `forall`, and for what a property can assume.
Take smaller sets, or name each goal alone: [Limits](temporal.md#limits) says more.

## No variant and no mutant breaks the invariant

`goint check` wants a proof that each invariant can fail.
Add a [mutant](mutants.md) that breaks it.

## No model of a list uses this file

`goint check ./...` found a `.qnt` file that no `goint.yaml` has.
Add its module to `models`, or to [`testdata`](goint-yaml.md#test-data) if only tests of code use it.

## No directory above has a .git

The paths of test data start at the root of the repository, and goint looks for `.git` to find it.
Elsewhere, say which directory it is, as in `goint generate --root .`.

## A mutant does not work

- **The line does not have the code after `//@-`, or has it more than once.** The spec has changed. Copy the code again, and take more of it if it is not unique in its line.
- **No model has it, or several.** The error says what goint looked for. [The model](mutants.md#the-model) has the rule.
- **The mutant breaks nothing.** Either the invariant is too weak, or the change does no harm. If another part of the spec protects the rule, too, see [A rule in two places](mutants.md#a-rule-in-two-places).
- **The mutant has a mistake.** The spec with the change must still be correct.

## `goint generate` or a test with histories says something

[What goint tells you](histories.md#what-goint-tells-you) has each message about histories, with what to do:

- pairs of facts do not fit into the limit, or the model is too large
- `init` allows several states
- an invariant is false, so there are no histories
- mutants that no step can notice, or conditions without `//goint:refuses`
- two steps look the same, or a comment stands in a wrong place

## `goint generate -check` fails

The spec or the version of goint has changed since somebody wrote the file.
Run `goint generate`, look at the changes, and commit them.

## goint and Quint do not agree

Look at [Differences from Quint](differences.md).
If it is not there, one of the two has a bug.
Please [report it](https://github.com/ymmt2005/goint/issues) with the spec, as small as you can make it.
