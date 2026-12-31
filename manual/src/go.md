# Testing Go code against a spec

A checked design says nothing about the code.
Somebody can still forget the second look for a free seat.
The Go package [`mbt`](https://pkg.go.dev/github.com/ymmt2005/goint/mbt) takes test data straight from the spec, so an ordinary `go test` compares the two.

It needs Go 1.27 or later:

```bash
go get github.com/ymmt2005/goint
```

All files on this page are in [one directory](https://github.com/ymmt2005/goint/tree/main/manual/examples/tickets), together with `tickets.qnt` from [Your first check](first-check.md).

The data can be of these kinds:

| | What it is | What it finds |
|---|---|---|
| **Cases** | Inputs with their answers | Mistakes in a function that decides something |
| **Histories** | Runs of the spec, with the state after each step | Mistakes that need several steps |

## Cases

The price of a ticket depends on the age, and on whether somebody is a member.
The spec has the rule, and a table `cases` with every kind of person.
This is `prices.qnt`:

```quint
{{#include ../examples/tickets/prices.qnt}}
```

`cases` is an ordinary definition, so you decide what is in it.
Take the values at both sides of each limit, such as 17 and 18.

This is the code, `prices.go`:

```go
{{#include ../examples/tickets/prices.go}}
```

And this is the whole test, `prices_test.go`:

```go
{{#include ../examples/tickets/prices_test.go}}
```

If the spec gets a new field, the test fails until the struct has it, too.
So a change of the spec cannot go unnoticed.

## Histories

The mistake with the last seat needs four steps, and no table of cases would find it.
For that, a module describes runs.
This is the first one in `tickets_histories.qnt`:

```quint
{{#include ../examples/tickets/tickets_histories.qnt:runs}}
```

`historyInit` and `historyStep` are like `init` and `step`, and here they are the same.

goint chooses the runs, and you need not say which.
Together, they have **each pair of facts with each action**, if the shop can get there.
For example, a payment is an action, that all tickets are sold is one fact, and that Bob is on the page to pay is another.
So some run has a payment of Bob when all tickets are sold, and that is the dangerous case.
[Data files](data-files.md#histories) has the exact rule, and [what such histories find in real systems](data-files.md#why-these-steps).

The code of the shop, `shop.go`:

```go
{{#include ../examples/tickets/shop.go}}
```

The test makes each step happen in the shop, and then compares the shop with the spec.
This is `shop_test.go`:

```go
{{#include ../examples/tickets/shop_test.go}}
```

- **`h.States`** has the states of a run, and **`h.Steps`** the steps between them: the name of the action, such as `pay`, and its data.
- **`With`** puts the data into a struct. The field has the name of the parameter in the spec, which is `b`.
- **`mbt.Variant`** is a value of a type like `Page`, as text.

## When the code is wrong

Suppose that `Pay` does not look for a seat:

```text
--- FAIL: TestShop/2 (0.00s)
    shop_test.go:45: state 4: a ticket for bob: true, want false
        The spec up to there, with what each step changed:
          0: page = {"ann": "Choosing", "bob": "Choosing"}, sold = 0
          1: choose {"b": "bob"}: page = {"ann": "Choosing", "bob": "Paying"}
          2: choose {"b": "ann"}: page = {"ann": "Paying", "bob": "Paying"}
          3: pay {"b": "ann"}: page = {"ann": "Done", "bob": "Paying"}, sold = 1
          4: pay {"b": "bob"}: page = {"ann": "Done", "bob": "Done"}
```

It is the same story that `goint verify` told about the first spec, now for the real code.

## Good histories

This does not depend on the language of your code.

**Keep the module small**, since goint visits all its states.
Two buyers and one seat are enough to sell a seat twice.
For a module that is too large, the test fails until you set `MaxStates`, and then it uses [random runs](data-files.md#if-the-model-is-too-large).
If the histories need more than 100,000 steps, it fails until you set [`MaxSteps`](data-files.md#the-limit).

**Compare what the code really has.**
In the example, that is the number of sold tickets and the pages.
A history can only find a mistake that the test can see.

### What the code must refuse

The runs above have only steps that the design allows.
Nobody pays twice in them, so a shop that lets people do that would pass.

So let a module also try what is not allowed.
Such a step changes nothing in the shop, and the variable `why` says why the shop must refuse it.
This module stands below the first one in `tickets_histories.qnt`:

```quint
{{#include ../examples/tickets/tickets_histories.qnt:refusals}}
```

`whyNotChoose` and `whyNotPay` turn the conditions of `choose` and `pay` into reasons.
`why` has **all** reasons that are true, and not only the first one.
No step reads `why`, so its value after the step is a fact, and the runs have a step for each reason alone.
That matters: if Ann has her ticket and the show is sold out, there are two reasons why she cannot choose again.
A shop that forgets to look at her page still refuses, since there is no seat.
Only a run in which she chooses again while there is a seat finds the mistake.

[The test](https://github.com/ymmt2005/goint/tree/main/manual/examples/tickets/refusals_test.go) is like the one above, and also compares whether the shop refuses with `why`.
If `Pay` only looks whether a buyer has chosen before, Ann can pay twice:

```text
--- FAIL: TestRefusals/5 (0.00s)
    refusals_test.go:43: state 5: the shop refuses tryToPay {"b": "ann"}: false, and the reasons for it are [wrong page]
        The spec up to there, with what each step changed:
          0: page = {"ann": "Choosing", "bob": "Choosing"}, sold = 0, why = []
          1: tryToChoose {"b": "ann"}: page = {"ann": "Paying", "bob": "Choosing"}
          2: tryToChoose {"b": "bob"}: page = {"ann": "Paying", "bob": "Paying"}
          3: tryToPay {"b": "ann"}: page = {"ann": "Done", "bob": "Paying"}, sold = 1
          4: tryToChoose {"b": "ann"}: why = ["sold out", "wrong page"]
          5: tryToPay {"b": "ann"}: why = ["wrong page"]
```

## Good to know

- **The spec must be in the same Go module as the test.** Otherwise, `go test` would not notice a change of it, and show an old result.
  For a spec from elsewhere, let [`goint generate`](other-languages.md) write a file, and read it with `mbt.File`.
- **List the specs in `goint.yaml`, too**, under [`testdata`](goint-yaml.md#test-data).
  `goint check ./...` does not know what a Go test reads, and fails for a `.qnt` file that no list has.
  You need not run `goint generate` for that.

[Data files](data-files.md) has the exact rules for cases and histories.
[examples/login](https://github.com/ymmt2005/goint/tree/main/examples/login) is a larger example: signing in with a code that comes by mail.
[examples/oauth/codeflow](https://github.com/ymmt2005/goint/tree/main/examples/oauth/codeflow) tests an OAuth server and its client over HTTPS, with an attacker.
