# What must happen at some time

An invariant says that something bad never happens.
It cannot say that something good happens at last: that every request gets an answer, or that a job does not wait forever.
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
`strongFair` promises more than `weakFair`, so take it only if you need it.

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
  goint looks at the fairness on the left side of an `implies` or a `leadsTo`, as in the examples above, and not at one that is part of an `if` or an `iff`.
- **goint needs all states** for an answer. If it stops at a limit, there is none.
- **It needs more memory** than for invariants, since it also has to know the steps between the states.
- **A mistake counts in every state.** `m.keys().contains(k) leadsTo m.get(k) > 0` is a mistake if some state does not have k, because goint looks at both sides in all states. Write `m.keys().contains(k) and m.get(k) > 0` for the right side.
- **A property can be too large.** The set of a `forall` or an `exists` can have 1000 elements, and with all of them written out, a property can have 10,000 parts.
  Many different assumptions in one property can be too much as well, such as more than 62 `weakFair` or 38 `strongFair`, where an action counts with each of its arguments. goint then ends with `[failure]` and the exit code 2, and never with a wrong answer. Smaller sets most often show the same mistakes.
  [TLC has such limits, too](https://github.com/ymmt2005/goint/blob/main/docs/differences.md#what-each-checker-can-do), but others.

goint checks each of its answers before it shows it: a behavior against the property, and an `[ok]` by a proof.
[How it works](https://github.com/ymmt2005/goint/blob/main/docs/temporal.md) is a document of its own.

## In a project

In a [goint.yaml](project.md), `temporal` has the properties of a model that must hold.
Mutants and variants can break them like an invariant:

```yaml
{{#include ../examples/temporal/goint.yaml}}
```

<!-- in temporal -->
```console
$ goint check
[ok] printer: holds (4 states)
[ok] printer: mutant "the printer does not serve bob" breaks servedIfFair (4 states)
2 of 2 checks came out as they must
```

Something must break each property on the list.
This matters even more than for invariants, since a property can also be true because of an assumption that says too much.
