# Your first check

A small shop sells tickets for a show.
There is one seat left, and two people want it.
Does the shop ever sell the seat twice?

## Write the spec

Save this as `tickets.qnt`:

```quint
{{#include ../examples/first/tickets.qnt}}
```

These are the parts of a spec:

- **Variables** (`var`) are the state: how many tickets are sold, and the page that each buyer is on.
- **`init`** sets the first state.
- **`step`** says everything that can happen next.
  Here, any buyer can choose a ticket or pay.
  `nondet b = BUYERS.oneOf()` chooses a buyer, and goint tries each one. `any { ... }` takes one of its lines.
- **Actions**, such as `pay`, say when something is possible, and what it changes.
  `sold' = sold + 1` sets the value of `sold` in the next state, and a line without `'` is a condition. `all { ... }` is possible only if all of its conditions are true.
- An **invariant** must be true in every state.
- An **observation** must be true in some state.
  It shows that the spec can do something at all.

The shop looks careful: it lets nobody go on to pay unless there is a seat.

## Check it

<!-- in first, exit code 1 -->
```console
$ goint verify tickets.qnt
State 0
  sold = 0
  page = Map("ann" -> Choosing, "bob" -> Choosing)

State 1
  > b = "ann"
  > choose(b = "ann")
  page.get("ann"): Choosing -> Paying

State 2
  > b = "bob"
  > choose(b = "bob")
  page.get("bob"): Choosing -> Paying

State 3
  > b = "ann"
  > pay(b = "ann")
  sold: 0 -> 1
  page.get("ann"): Paying -> Done

State 4
  > b = "bob"
  > pay(b = "bob")
  sold: 1 -> 2
  page.get("bob"): Paying -> Done

State 4 in full
  sold = 2
  page = Map("ann" -> Done, "bob" -> Done)

[violation] neverOversold: false after 4 steps

Found a violation (9 states, up to 4 steps, 2.3ms)
```

goint found the mistake, and this is the shortest way to it.
Read it from the top:

1. Ann chooses the ticket. There is a seat, so the shop asks for the payment.
2. Bob chooses the ticket, too. Ann has not paid yet, so there still is a seat, and the shop asks Bob to pay, too.
3. Ann pays.
4. Bob pays, and the seat is sold twice.

Each state shows only what changed.
The lines with `>` say which action it was, and which value `nondet` picked.

A normal test of the shop would hardly find this, since it needs two buyers in just this order.
goint tried every order.

## Fix it

The shop must look again when the payment arrives.
Change `pay`:

```quint
{{#include ../examples/fixed/tickets.qnt:pay}}
```

<!-- in fixed -->
```console
$ goint verify tickets.qnt
[ok] No violation found (9 states, up to 4 steps, 1.3ms)
Checked invariants: neverOversold
Reached observations: soldOut
```

Now `neverOversold` is true in all 9 states, whatever the buyers do.
The observation `soldOut` is reached, so the shop does sell the ticket.

## Prove that the check works

An invariant can be true for a bad reason, such as a typing mistake in the invariant itself.
So let goint put the mistake back, and see whether the invariant notices.
Such a deliberate mistake is a *mutant*, and it is a comment above the code that it changes:

```quint
{{#include ../examples/checked/tickets.qnt:pay}}
```

goint takes out the code after `//@-`, and puts in the code after `//@+`. Then `neverOversold` must break.

Save this as `goint.yaml`, beside the spec, so that goint knows what to check:

```yaml
{{#include ../examples/checked/goint.yaml}}
```

<!-- in checked -->
```console
$ goint check
[ok] tickets: holds (9 states)
[ok] tickets: mutant "a payment does not look for a seat" breaks neverOversold (9 states)
2 of 2 checks came out as they must
```

The first line says that the spec holds.
The second one says that `neverOversold` really catches the mistake.

**From now on, use `goint check`.** It does all that `goint verify` does for each model on the list, and you need no flags.
It also fails if no state reaches an observation, or if nothing checks an invariant.
`goint verify` is for a new spec, and for a quick question in between.

## Where to go next

- [Testing code against a spec](testing-code.md) finds the same mistake in the real code of the shop, in Go or in any other language.
- [Checking a project](project.md) explains `goint.yaml`.
- [Checking every state](verify.md) has more about `goint verify`.
