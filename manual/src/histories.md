# Working with histories

[Testing code against a spec](testing-code.md#histories) says what a history is, and what a test does with it.
This page says how to get good histories, and what to do when goint warns about them.
It needs no experience with models, and it holds for tests in any language.

If you know `quint run --mbt`, you can begin with [the last part](#if-you-come-from-quint).

## Which histories you get

You do not say which runs you want. goint visits every state of the spec, and then chooses.

### Facts

goint takes each state apart into **facts**. Take a step from the shop: Ann has her ticket, and now Bob pays. These are facts of this step:

- `sold` is 1.
- Ann is on the page `Done`.
- Bob is on the page `Paying`.
- The buyer `b` is Bob.
- The answer is that Bob gets no ticket.

### Pairs of facts

Many mistakes need two circumstances at once.
A payment works, and a sold-out show works, but the payment for a sold-out show does not.

So the histories have **each pair of facts with each action**, wherever the spec allows it.
The step above is there since "one ticket is sold" and "Bob is on the page to pay" are a pair.
Nobody had to think of it.

All possible runs would be far too many for a test, but the pairs fit into few steps, since one step has many of them.
For example, the model of [an OAuth server](https://github.com/ymmt2005/goint/tree/main/examples/oauth/codeflow) with an attacker has 5,208 states, and its histories have 648 steps.

### Steps after the interesting one

A call can give the right answer and still break something inside of the code.
Only a later call shows that.
So a history goes on: first as long as a next step has a new pair, and then for up to three more steps.

### Mutants

A [mutant](mutants.md) is a deliberate mistake in the spec, in a comment above the code that it changes.
`goint check` uses it to see whether your invariants are any good.
The histories use it, too: somebody could make the same mistake in the code.
So they have a step that comes out differently with the mutant.

If you know of a mistake that people make, write it as a mutant.
Then you know that some history shows it.

[How goint chooses histories](choosing-histories.md) has the exact rules, and [figures from real systems](choosing-histories.md#why-these-steps).

## What the code must refuse

A design says what is allowed. `choose` has two conditions, and is possible only if both are true:

```quint
  action choose(b) = all {
    page.get(b) == Choosing,
    sold < SEATS,
    ...
```

So no step of this design is a mistake of a buyer.
Histories from it would never pay twice, and a shop that lets people do that would pass the test.

Say above a condition that **the code must refuse the call if it is false**:

```quint
{{#include ../examples/tickets/tickets.qnt:choose}}
```

Now the histories also have calls that the shop must refuse.
Such a step changes nothing, and `refused` has the reasons:

```json
{"step": {"action": "choose", "with": {"b": "ann"}, "refused": ["sold out", "wrong page"]}}
```

- **The text is for people.** It shows up when a test fails. Without one, the condition itself is the reason.
- **A step has all reasons**, and not only the first one.
  Each reason is a fact, so there are steps with one reason alone.
  That matters: if Ann has her ticket and the show is sold out, a shop that forgets to look at her page still refuses.
  Only a call with one single reason finds the mistake.
- **Your test need not compare the reasons.** Whether the code refuses is what matters. Compare them if the code has an error for each, but think about which one it finds first.

The comments change nothing else.
`goint check`, `goint verify` and Quint check the same design with them as without.

### Which conditions need the comment

Not every condition is a rule of your code. Ask what happens if somebody tries it anyway:

| The condition | Example | The comment |
|---|---|---|
| A rule that the code must enforce | Only who has chosen can pay | **Yes** |
| A limit that keeps the model small | `sent < 2`, for a server that sends codes by mail: the model has only two codes, but people can ask for a third one | No, since the code would rightly accept the call |
| Something that nobody can try | A code from the mail before, when there is only one mail | No, since the test could not make the call |

goint cannot know which is which.
So it lists the conditions without the comment as soon as the spec has one with it:

```text
no history has a call that only one of these conditions forbids, since they have no //goint:refuses: code_flow.qnt:78, 104, …
```

Go through them once. If each is a limit or something impossible, you are done. The note stays, since a new condition could join them.

### When no refusal comes

goint only tries the calls that `step` offers.
In the shop, `nondet b = BUYERS.oneOf()` offers each buyer in every state, so the wrong ones come, too.

Suppose that `step` offered only the buyers who may pay:

```quint
nondet b = BUYERS.filter(b => page.get(b) == Paying).oneOf()
pay(b)
```

Then no history would have a payment by anybody else. If the condition in `pay` has a comment, goint says that it refuses no call:

```text
goint found no call that the code must refuse because of these //goint:refuses: tickets.qnt:37
```

So let `step` choose from everybody, and put the condition into the action, with a comment above.

## What the code must answer

Often, the state says enough: if `sold` goes up, somebody got a ticket.
If the answer of the code is a rule of its own, write it **inside the action, above its `all { ... }`**:

```quint
{{#include ../examples/tickets/tickets.qnt:pay}}
```

`sold < SEATS` is a value, in the state *before* the step.
It can be anything that the spec can say there: a number, a record, or a `val` that stands above it.
Each step of `pay` now has it, unless the shop must refuse the call:

```json
{"step": {"action": "pay", "with": {"b": "bob"}, "answer": false}, "page": {"ann": "Done", "bob": "Done"}}
```

The answer is a fact, too. So the histories have it with each other fact, such as "no ticket" for Ann and for Bob.

### A refusal, or an answer?

Some calls fail, but change something.
In [examples/login](https://github.com/ymmt2005/goint/tree/main/examples/login), people sign in with a code from a mail. A wrong code counts, and after three of them, the right one does not work any more either.
So a wrong entry is no refusal, but a normal step, and its answer says that it was wrong:

```quint
{{#include ../../examples/login/login.qnt:enter}}
```

| The call | Write |
|---|---|
| Must fail, and change nothing | `//goint:refuses` above the condition |
| Fails, and changes something that the spec has | An ordinary step, with `//goint:answer` for what the code says |
| Works, and the state shows everything | Nothing |
| Works, and returns something that the state does not show | `//goint:answer` |

[How goint chooses histories](choosing-histories.md#refusals-and-answers) has the exact rules for both comments.

## What goint tells you

goint says when it leaves out something that the spec has.
It cannot say what the spec leaves out: **if no condition has `//goint:refuses`, the histories have no call that the code must refuse, and there is no message.**

These messages do not stop anything. `goint generate` prints them, and with `mbt.Spec`, they are in the log of the test, which `go test -v` shows:

| Message | What it means | What to do |
|---|---|---|
| *no step can notice these mutants* | In every state, the mutant does the same as the design, or only allows more | If it takes a check away that the code must have, put `//goint:refuses` above the condition. Otherwise, nothing |
| *goint found no call that the code must refuse because of these //goint:refuses* | The condition is never false when everything else allows the call, or an argument has no value then. With random runs, they may just not have met such a call | [Let `step` offer more calls](#when-no-refusal-comes). If the condition is always true, delete the comment |
| *the code must refuse calls for these reasons, but no history has such a call* | Only with random runs: a reason is so rare that none of the kept runs has it | More steps, or a small model as well |
| *no history has a call that only one of these conditions forbids* | These conditions have no `//goint:refuses` | [Go through them once](#which-conditions-need-the-comment) |

These are warnings of `goint generate`, which writes the file all the same. A test with `mbt.Spec` fails until you decide:

| Message | What it means | What to do |
|---|---|---|
| *… % of the pairs of facts do not fit into 100000 steps* | [The histories are too long](#when-the-histories-get-too-long) | Make the model smaller, or set a limit |
| *The model is too large to choose from all of its steps* | [goint cannot visit every state](#when-the-model-is-too-large) | Make the model smaller, or accept random runs |

And with these, there are no histories:

| Message | What it means | What to do |
|---|---|---|
| *init allows … states, and a history needs one to start from* | A test must know where to begin | Let `init` choose nothing. If the design needs a choice there, write [`historyInit` and `historyStep`](testing-code.md#a-spec-for-your-own-code) |
| *… allows no step* | The spec does nothing after `init`, or the code must refuse every call | Look at the conditions of the actions with `goint run` |
| *[violation] … so there are no histories* | An invariant is false, so the design is wrong | Look at it with `goint verify`, and repair it first |
| *… must stand above what an action does* | `//goint:answer` is above the `action`, for example | Put it inside, [above the `all { ... }`](#what-the-code-must-answer) |
| *… can lead from one state to different ones, or has different answers there* | Two steps look the same to the test, and only one is right | Give each alternative an action of its own, or make the choice a parameter |

## When the histories get too long

By default, all histories of a module have at most 100,000 steps together.
If that is not enough for all pairs, `goint generate` writes what fits, and warns. It also says which variables have the most facts:

```text
[ok] grid.json: 404 histories with 100000 steps, from 40401 states, 5 MB, written
  [warning] 39% of the pairs of facts do not fit into 100000 steps. Set maxSteps to 120200 to have all of them, or to 100000 to accept this.
  Most facts come from a (201), b (201).
```

The number of steps grows with the number of *different facts*, and not only with that of the states. So these help, best first. [Large models](large-models.md#make-the-model-smaller) has more ideas.

1. **Take fewer values.** Here, `a` counts to 200. Does the code do anything at 150 that it does not at 3? Two buyers, three attempts and one seat are often enough.
2. **Take only the values at the limits**, such as 0, 1, the largest one that is allowed, and the first one that is not.
3. **Split the model**, if it has two parts that have little to do with each other.
4. **Set `maxSteps`** in [`goint.yaml`](goint-yaml.md#test-data), or `MaxSteps` in `mbt.Spec`, to what your test has time for. This is right if each step of your test is fast. You then say yourself what is enough, and the warning is gone.

A test with `mbt.Spec` fails until you decide. If it only wrote to its log, nobody would read that.

## When the model is too large

goint must visit every state to know which pairs there are.
A model with hundreds of millions of states is too large for that, such as a protocol with five servers.
Then goint makes random runs, keeps the best of each ten, and warns:

```text
[ok] raft.json: 638 histories with 40000 steps, from random runs, 27 MB, written
  [warning] The model is too large to choose from all of its steps. These histories are 638 random runs, chosen from 6380.
  What happens only in other runs is not tested.
```

They are not a poor substitute. In [our measurements](choosing-histories.md#why-these-steps), they find most mistakes, too.
But **nobody knows what is missing**: a rare situation can be in none of them, and goint cannot say so.

- **Set `maxStates`** in [`goint.yaml`](goint-yaml.md#test-data), or `MaxStates` in `mbt.Spec`, such as 1,000,000. Then goint does not search for minutes before it takes random runs, and the file is the same on every computer.
- **Use a small model as well**, with fewer servers, in a second entry of the list. The small one has every pair of facts, and the large one has situations that need more of everything.
- **Let your machine do more** if there is time: `maxSteps` is 40,000 here, and more steps find more.

A test with `mbt.Spec` fails until you set `MaxStates`, for the same reason as above.
[How goint chooses histories](choosing-histories.md#if-the-model-is-too-large) has the details.

## Test the test

A test that passes says little until you have seen it fail.
Put a mistake into your code, and run the test:

1. Take a check away, such as the second look for a seat.
2. Take away a check with `//goint:refuses` in the spec.
3. Forget to save something, such as the count of wrong entries.

If the test does not notice, ask in this order:

- **Does the test compare it?** Most often, this is the reason.
- **Does the spec have it?** A history knows nothing about a rule that the spec leaves out. Write a normal test for that.
- **Does the model have room for it?** A limit of three wrong entries needs a model that goes to three.

## If you come from Quint

Histories have the same purpose as the traces of `quint run --mbt`: a test repeats them in the code.
Your spec stays a Quint spec, and `init` and `step` need no change.
These things are different:

| Quint | goint |
|---|---|
| `quint run --mbt` makes random traces. You choose the seed, and how many | goint visits every state, and chooses runs with each pair of facts. There is no seed, and the same spec always gives the same histories with the same version of goint |
| `mbt::actionTaken` | `action` of a step. [The names differ](choosing-histories.md#what-a-step-is) in a few cases where Quint gives none |
| `mbt::nondetPicks` has the choices with `nondet` | `with` has the arguments of the action, and the choices that the action makes itself. A choice in `step` is there only as the argument that it becomes, with the name of the *parameter* |
| Each state is there in full, in the ITF format with `#map` and `#set` | Plain JSON, and only the variables that change |
| An action whose condition is false is never in a trace | With `//goint:refuses`, it is there as a refused call |
| A variable such as `lastResult`, only for the test | `//goint:answer` |
| You choose invariants for the runs with `--invariant` | goint checks all invariants of the module, and gives no histories if one is false |

- **Give the model an end.** `quint run` stops after some steps, so a counter in your spec may grow for ever. goint wants to visit every state. Add a limit such as `sent < 2`, without `//goint:refuses`.
- **`init` must allow exactly one state.** If yours chooses something, or if a test needs other choices than the design, define [`historyInit` and `historyStep`](testing-code.md#a-spec-for-your-own-code).
- **Delete variables that are only for the test**, such as the last action and its result. They make more states, and the step already has both.

### If you use Quint Connect

Your code stays as it is. The driver becomes the loop over the steps:

| Quint Connect | goint |
|---|---|
| `#[quint_run]` | `mbt.Spec` in Go, or a file of `goint generate` |
| A branch of `switch!` in `Driver::step` for each action | The same in your language, such as a `switch` over `s.Action` in Go |
| The branch `init` | None. The first state of a history is the initial state |
| `State::from_driver` | A comparison of the code with the state after each step. In Go, this is the second function of `Replay` |
| An action without a name stops the test | The step has [the name of the action around it](choosing-histories.md#what-a-step-is) |
| `#[quint_test]` repeats one `run` of the spec | Nothing. `goint test` checks such a `run`, but only in the spec |

There is no package for Rust. A test there reads the JSON files, as [in any other language](other-languages.md).

[Moving from Quint](moving-from-quint.md#in-place-of-quint-run---mbt) has the steps of the move, and compares how many mistakes both find.
