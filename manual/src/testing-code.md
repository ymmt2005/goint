# Testing code against a spec

A checked design says nothing about the code.
Somebody can still forget the second look for a free seat.

So let the spec test the code, too: goint takes inputs and whole runs from it, and your test repeats them in the real code.
This works in [Go](go.md) and in [any other language](other-languages.md).
This page explains what they have in common, with the shop of [Your first check](first-check.md).

## Cases or histories?

| | What it is | Use it for |
|---|---|---|
| **Cases** | Inputs with their answers | A function that decides something, and remembers nothing |
| **Histories** | Runs of the spec, with the state after each step | Everything that remembers something, such as a shop, a server or a lock |

A spec can give both.

## Cases

The price of a ticket depends on the age, and on whether somebody is a member.
The spec has the rule, and a table `cases` with every kind of person.
This is `prices.qnt`:

```quint
{{#include ../examples/tickets/prices.qnt}}
```

`cases` is an ordinary definition, so you decide what is in it.
Take the values at both sides of each limit, such as 17 and 18.

goint works out the table. These are the first cases:

```json
{{#include ../examples/tickets/testdata/quint/prices.json:2:6}}
```

The test calls the code with each input, and compares the answer with `want`.

## Histories

The mistake with the last seat needs four steps, and no table of cases would find it.
For that, a test repeats whole runs of the spec.

For a normal test, somebody thinks of a situation, and writes down what must come out.
So a mistake stays where nobody has thought of the situation: two buyers choose the last ticket, and then both pay.

A spec already says what must come out in *every* situation.
So goint picks the situations, and your test only has to carry them out:

| Word | Meaning | In the shop |
|---|---|---|
| **State** | The values of all variables at one time | One ticket is sold, and Bob is on the page to pay |
| **Action** | Something that can happen | `choose`, `pay` |
| **Step** | One action, with its data | Bob pays |
| **History** | An initial state, and steps from there | Ann chooses, Bob chooses, Ann pays, Bob pays |

This is one history of the shop:

```json
{{#include ../examples/tickets/testdata/quint/histories.json:2:5}}
```

The first line is the state at the beginning.
Each other line is a step, with the variables that it changes.
In the second step, Bob wants to pay, but he is still on the page to choose. The shop must refuse that.
The last one has an answer: Ann gets a ticket.
Two comments in the spec say [what the code must refuse and answer](histories.md#what-the-code-must-refuse).

### What your test does

For each history, the test does this:

1. **Start fresh**, with a new shop or an empty database.
2. **Carry out the step.** The name of the action says which function to call, and `with` has its arguments.
3. **Compare the answer**: what the code returns, or that it refuses the call.
4. **Compare the state** of the code with that of the spec, also after a call that the code refused. Then go on with the next step.

**The test can only find what it compares.**
The spec of the shop has `sold` and `page`, and the shop has both, too.
If your code does not show something, look for another way to see it, such as a query.
A variable that is only there for the check of the design, such as a count of all sign-ins, needs no comparison. Say so in the test.

## A spec for your own code

You write the spec yourself. goint does not read your code, and that is the point: the two can only disagree if they are two.
A spec is much shorter than the code, since it leaves out all that the rules do not need.

1. **Choose one part** with rules that matter, and with several people or processes: a payment, a lock, a sign-in. Leave out the rest.
2. **Write down what a caller can do**, and not how the code works. Each of these is an action, and its choices are parameters, as in `pay(b)`. Then a step says all that the test needs to know.
3. **Take as variables what the rules need**, and what your test can see in the code. These are not the tables of your database.
4. **Write what must never happen** as an invariant, and check the design with [`goint check`](project.md) first. A test against a wrong design is worth little.
5. **Keep it small, and give it an end.** Two buyers and one seat are enough to sell a seat twice. goint visits every state, so a number must not grow for ever: stop it with a condition such as `sent < 2`. [Large models](large-models.md#make-the-model-smaller) has more about this.
6. **Let `init` allow exactly one state**, since a test must know where to begin. If the test needs another start or other choices than the design, define the actions `historyInit` and `historyStep`. goint takes these in place of `init` and `step`.
7. **Say what the code must refuse**, with [`//goint:refuses`](histories.md#what-the-code-must-refuse). Without it, no history has a call that is not allowed.

## Next

- [Tests in Go](go.md) or [Tests in other languages](other-languages.md) has a complete test.
- [Working with histories](histories.md) says how to get good histories, and what to do when goint warns about them.
