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
For that, a test repeats whole runs of the spec.

goint chooses the runs, and you need not say which.
Together, they have **each pair of facts with each action**, if the shop can get there.
For example, a payment is an action, that all tickets are sold is one fact, and that Bob is on the page to pay is another.
So some run has a payment of Bob when all tickets are sold, and that is the dangerous case.

`tickets.qnt` is ready for that. Comments say what else the test needs to know:

```quint
{{#include ../examples/tickets/tickets.qnt:choose}}

{{#include ../examples/tickets/tickets.qnt:pay}}
```

- **`//goint:refuses`** stands above a condition. If it is false, the shop must refuse the call. The runs then have such calls, too.
- **`//goint:answer`** has what the shop must answer: here, whether the buyer gets a ticket.

[Working with histories](histories.md) explains both, and how to get good histories.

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
- **`Refused`** has the reasons why the shop must refuse the step, or nothing. Then the state stays the same.
- **`Answer`** gets the value of `//goint:answer`.
- **`mbt.Variant`** is a value of a type like `Page`, as text.

## When the code is wrong

Suppose that `Pay` does not look for a seat:

```text
--- FAIL: TestShop/7 (0.00s)
    shop_test.go:57: state 4: a ticket for bob: true, want false
        The spec up to there, with what each step changed:
          0: page = {"ann": "Choosing", "bob": "Choosing"}, sold = 0
          1: choose {"b": "bob"}: page = {"ann": "Choosing", "bob": "Paying"}
          2: choose {"b": "ann"}: page = {"ann": "Paying", "bob": "Paying"}
          3: pay {"b": "ann"} (answer: true): page = {"ann": "Done", "bob": "Paying"}, sold = 1
          4: pay {"b": "bob"} (answer: false): page = {"ann": "Done", "bob": "Done"}
```

It is the same story that `goint verify` told about the first spec, now for the real code.

And if `Pay` only looks whether a buyer has chosen before, Bob can pay twice:

```text
--- FAIL: TestShop/5 (0.00s)
    shop_test.go:57: state 3: the shop refuses pay: false, and the reasons for it are ["wrong page"]
        The spec up to there, with what each step changed:
          0: page = {"ann": "Choosing", "bob": "Choosing"}, sold = 0
          1: choose {"b": "bob"}: page = {"ann": "Choosing", "bob": "Paying"}
          2: pay {"b": "bob"} (answer: true): page = {"ann": "Choosing", "bob": "Done"}, sold = 1
          3: pay {"b": "bob"} (refused: wrong page): nothing
```

## Good to know

- **The spec must be in the same Go module as the test.** Otherwise, `go test` would not notice a change of it, and show an old result.
  For a spec from elsewhere, let [`goint generate`](other-languages.md) write a file, and read it with `mbt.File`.
- **List the specs in `goint.yaml`, too**, under [`testdata`](goint-yaml.md#test-data).
  `goint check ./...` does not know what a Go test reads, and fails for a `.qnt` file that no list has.
  You need not run `goint generate` for that.
- **Keep the module small**, since goint visits all its states. Two buyers and one seat are enough to sell a seat twice.
  If the module is too large, or its histories get too long, the test fails, and says which limit to set: [`MaxStates`](histories.md#when-the-model-is-too-large) or [`MaxSteps`](histories.md#when-the-histories-get-too-long).
- **Compare what the code really has**, such as the number of sold tickets. A history can only find a mistake that the test can see.

[Data files](data-files.md) has the exact rules for cases and histories.
[examples/login](https://github.com/ymmt2005/goint/tree/main/examples/login) is a larger example: signing in with a code that comes by mail.
[examples/oauth/codeflow](https://github.com/ymmt2005/goint/tree/main/examples/oauth/codeflow) tests an OAuth server and its client over HTTPS, with an attacker.
