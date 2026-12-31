# Temporal properties

Skip this page until your invariants hold. Most specs start without temporal properties.

An invariant says that something bad never happens.
It cannot say that something good happens in the end: that every request gets an answer, or that a job does not wait forever.
A spec in which nothing ever happens keeps every invariant.

**Temporal properties** can say this.
`goint verify --temporal` checks them for every behavior of the spec, however long it goes on.

## A first property

Two people share a printer.
They ask for a page, and the printer prints it:

```quint
{{#include ../examples/temporal/printer.qnt:model}}
```

Whoever asks for a page should get it.
`p leadsTo q` means: whenever p is true, q is true at that time or later.

```quint
{{#include ../examples/temporal/printer.qnt:served}}
```

Does it hold?

<!-- in temporal, exit code 1 -->
```console
$ goint verify printer.qnt --temporal served
State 0
  waiting = Set()

State 1
  > p = "ann"
  > ask(p = "ann")
  waiting: added "ann"

Then it stays in state 1 forever

[violation] served: false for this behavior

Found a violation (4 states, up to 2 steps, 1.1ms)
```

goint shows a behavior that breaks the property.
Such a behavior has no end, so the trace says how it goes on.
Here, Ann asks for a page, and then nothing happens any more.

## Fairness

**A step may happen, but nothing says that it must.**
To the checker, a system that stops is as good as one that goes on.
So most properties need an assumption about what goes on, which is called *fairness*:

| Assumption | Meaning |
|---|---|
| `weakFair(A, vars)` | If the action A stays possible all the time, it happens |
| `strongFair(A, vars)` | If A is possible again and again, it happens, even if it is impossible in between |

`vars` are the variables that A changes: one of them, or a tuple as in `(x, y)`.
Write the assumption on the left side of an `implies`.

A good first one is that something happens as long as something is possible:

```quint
{{#include ../examples/temporal/printer.qnt:busy}}
```

<!-- in temporal, exit code 1 -->
```console
$ goint verify printer.qnt --temporal servedIfBusy
State 0
  waiting = Set()

State 1
  > p = "ann"
  > ask(p = "ann")
  waiting: added "ann"

State 2
  > p = "bob"
  > ask(p = "bob")
  waiting: added "bob"

State 2 in full
  waiting = Set("ann", "bob")

Then it goes back to state 1, and so on forever
  > p = "bob"
  > print(p = "bob")
  waiting: removed "bob"

[violation] servedIfBusy: false for this behavior

Found a violation (4 states, up to 2 steps, 900µs)
```

That is a real mistake in the design.
The system never stops, but it prints for one person again and again, and the other one waits forever.
`busy` says only that *something* happens.

So the property needs a printer that does not forget anybody:

```quint
{{#include ../examples/temporal/printer.qnt:fair}}
```

<!-- in temporal -->
```console
$ goint verify printer.qnt --temporal servedIfFair
[ok] No violation found (4 states, up to 2 steps, 1ms)
Checked temporal properties: servedIfFair
```

**An assumption is a promise that your real system must keep.**
Here, it means that the printer needs a queue, or another way to serve everybody.

### `weakFair` or `strongFair`

**Start with `weakFair`, and take `strongFair` only if your system really keeps that promise.** The difference is an action that is possible again and again, but not all the time.
A lock without a queue is such a case:

```quint
{{#include ../examples/temporal/lock.qnt:model}}
```

Do we get the lock at some time?

```quint
{{#include ../examples/temporal/lock.qnt:weak}}
```

<!-- in temporal, exit code 1 -->
```console
$ goint verify lock.qnt --temporal weak
State 0
  holder = ""

State 1
  > p = "others"
  > enter(p = "others")
  holder: "" -> "others"

Then it goes back to state 0, and so on forever
  > leave
  holder: "others" -> ""

[violation] weak: false for this behavior

Found a violation (3 states, up to 1 step, 1ms)
```

The others can take the lock each time before we do. This does not break `weakFair`, since we cannot enter while they have the lock.
With `strongFair`, it is enough that we can enter again and again:

```quint
{{#include ../examples/temporal/lock.qnt:strong}}
```

<!-- in temporal -->
```console
$ goint verify lock.qnt --temporal strong
[ok] No violation found (3 states, up to 1 step, 1ms)
Checked temporal properties: strong
```

**This `[ok]` says less than it seems.** goint does not check an assumption, it only believes it. A lock without a queue does not keep this one, so the `[ok]` would hide that somebody can wait forever.
If the lock has a queue, `strongFair` is right. It is better still to put the queue into the model: then `weakFair` is enough, and goint checks that the queue does its work.

## What a property can say

| Formula | True if |
|---|---|
| `always(p)` | p is true from now on |
| `eventually(p)` | p is true now or at some later time |
| `p leadsTo q` | Whenever p is true, q is true then or later |
| `always(eventually(p))` | p is true again and again |
| `eventually(always(p))` | At some time, p becomes true for good |
| `always(A.orKeep(vars))` | Each step that changes `vars` is one that A allows |
| `eventually(A.mustChange(vars))` | At some time, a step changes `vars` in a way that A allows |

- They can stand in each other, and in `and`, `or`, `not`, `implies`, `iff`, `if`, `forall` and `exists`. The set of a `forall` must not depend on the state.
- In `orKeep` and `mustChange`, `next(x)` is the value of x after the step: `always((next(n) > n).orKeep(n))` says that n only grows.
- `enabled(A)` is true in a state in which A is possible.

If p has no temporal operator in it, `always(p)` says the same as an invariant.
Write an invariant then: goint needs less memory for it, and shows a shortest way to the mistake.

## Good to know

- **goint checks only the properties that you name.** Many `temporal` definitions are only parts, such as `fair`, or are false on purpose.
- **Each property has its own answer.** Give several with commas, as in `--temporal fair,served`.
- **Read the warnings.** An assumption that nothing can meet makes every property true.
  If this is so after some state, goint says it, and shows the way there. Most often, the step does not have the action of the fairness.
  With a very large model, it can also say that it could not find this out, and at which limit.
  goint looks at the fairness on the left side of an `implies` or a `leadsTo`, as in the examples above, alone or in an `and` or a `forall`. It does not look at one inside an `or`, an `exists`, an `if`, an `iff` or another `implies` there.
- **goint needs all states** for an answer. If it stops at a limit before it has seen them, there is none. If the memory is not enough for one property, the others still get their answers.
- **It needs more memory** than for invariants, since it also has to know the steps between the states.
- **A mistake counts in every state.** `m.keys().contains(k) leadsTo m.get(k) > 0` is a mistake if some state does not have k, because goint looks at both sides in all states. Write `m.keys().contains(k) and m.get(k) > 0` for the right side.
  `enabled(A)` ends with the first way in which A is possible, and finds no mistake in a later one.

## In a project

The flag is good for trying things out. To check a property from then on, put its name into a [goint.yaml](project.md). Then `goint check` always checks it, and nobody has to remember the flag.
`temporal` has the properties of a model that must hold:

```yaml
{{#include ../examples/printer/goint.yaml}}
```

[Mutants](mutants.md) and variants can break them like an invariant:

```quint
{{#include ../examples/printer/printer.qnt:print}}
```

<!-- in printer -->
```console
$ goint check
[ok] printer: holds (4 states)
[ok] printer: mutant "the printer does not serve bob" breaks servedIfFair (4 states)
2 of 2 checks came out as they must
```

Something must break each property on the list.
This matters even more than for invariants, since a property can also be true because of an assumption that says too much.

## Why you can trust the answer

goint checks each of its answers before it shows it: a behavior against the property, and an `[ok]` by a proof.
A small part of goint does this, and it does not depend on the search.
[Lean](https://lean-lang.org), a proof assistant, has checked that a property holds if there is such a proof, and tests compare the code of goint with a program for which Lean has checked this.
You do not need Lean for any of it.

The proof in Lean is not about the code of goint itself, and it says nothing about whether goint reads your spec as Quint does.
For this, goint is [compared with Quint and TLC](https://github.com/ymmt2005/goint#does-it-give-the-same-results-as-quint).
[How it works](https://github.com/ymmt2005/goint/blob/main/docs/temporal.md) is a document of its own, and also lists [what is still to be trusted](https://github.com/ymmt2005/goint/blob/main/docs/temporal.md#the-checks).

## Limits

A property can be too large. goint then ends with `[failure]` and the exit code 2, or with `[incomplete]` and 3 at `--max-memory`, and never with a wrong answer.
Before that, it tries several ways to find an answer, which can take long and need much memory.

- **A `forall` or an `exists`** can have a set with 1000 elements. With all of them written out, a property can have 10,000 parts.
- **Many assumptions in one property** can be too much, such as more than 14 `leadsTo`.
- **Hundreds of `weakFair` or `strongFair` are no problem**, also under a condition: that only a process which never crashes is fair, as in `always(up(p)) implies weakFair(act(p), vars)`.
  Only if a process that has crashed can come back, a dozen of these can be too many.
- **Assumptions with many choices that depend on each other** can take longer than anybody wants to wait: for example, that each of 30 processes uses only one of its two doors in the end, and never the same one as the process next to it.

These help:

- **Take smaller sets.** They most often show the same mistakes.
- **Name each goal alone.** In place of one property `fair implies (p and q)`, write `fair implies p` and `fair implies q`. Then one that is too large does not take the answer of the other one with it.

[TLC has such limits, too](https://github.com/ymmt2005/goint/blob/main/docs/differences.md#what-each-checker-can-do), but others.
