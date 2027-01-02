# Testing Go code against a spec

A server signs people in with a code that comes by mail. `login.qnt` has its rules, and `login.go` a small server that follows them.

| Module | File | What it is for |
|---|---|---|
| `login` | `login.qnt` | The rule: what the server does with an entry |
| `login_design` | `login.qnt` | Every order of the steps, for `goint check`. The histories of `TestHistories` are runs of it |
| `login_cases` | `login.qnt` | Every entry in every state of a code, for `TestCases` |

`model/` and `model_test.go` are the same design and tests for [an experiment with models in Go](../../docs/gointml.md).

```
goint check examples/login      # is the design right?
go test ./examples/login        # does the server follow it?
```

`TestCases` compares one function with the rule. It cannot find a server that forgets to save the number of wrong entries, or lets a new code expire with the old one. `TestHistories` does: it makes each step
of the spec happen in the server, and compares the server with the spec after each one. Try it: change a line of `login.go`, or a rule in `login.qnt`.

The tests read the spec themselves, so there is nothing to generate. The files in `testdata/quint` are for tests in other languages. [The manual](https://ymmt2005.github.io/goint/data-files.html) describes them.
