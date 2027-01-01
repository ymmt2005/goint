# Testing an OAuth server and client against a model

`server.go` is a small authorization server, and `client.go` an app that people sign in to with it. The test sends them requests over HTTPS, also those of an attacker, and compares what happens with
[the model of the authorization code flow](../code_flow.qnt).

```
goint check examples/oauth            # is the design right?
go test ./examples/oauth/codeflow     # do the server and the client follow it?
```

| File | What it is for |
|---|---|
| `../code_flow.qnt` | The design, with an attacker, and comments with [what the server and the client must refuse](https://ymmt2005.github.io/goint/histories.html#what-the-code-must-refuse) |
| `codeflow_test.go` | Makes each step happen, and compares |
| `model/`, `model_test.go` | The same design and test for [an experiment with models in Go](../../../docs/gointml.md) |

The test plays the part of the world around the code: the browsers of the victim and of the attacker, and a server of the attacker, which keeps everything that it gets. After each step, it compares with the
model who has a token for whose account, and what the attacker knows. It also looks at who is signed in to the app in each browser.

`go test -v` says that no step can notice one mutant of the design. It is about the page on which the server asks the victim, and the server of this example has none. It also lists the conditions without `//goint:refuses`. They say
what the attacker cannot do or know, what the victim does not agree to, that nobody can answer in a flow that does not exist, and that the model has each flow and each code only once.

Try it: let `client.go` accept a wrong `iss`. The test then fails at a response that the client must refuse. What an attacker can do with it is a question for the design:

```
goint verify examples/oauth/code_flow.qnt --main=code_flow_no_iss --invariant=victimIsSafe
```

**The rest needs ordinary tests.** The model leaves out some checks, such as those of the redirect URI and of the client ID. The histories need not find a mistake there, so `TestServerAlone` and
`TestClientAlone` look at them.

The code is an example, and not for production. For instance, a code does not expire.

## How long it takes

With 16 CPUs of an Intel Core Ultra 9 285, on Linux (WSL 2):

| Command | Time |
|---|---|
| `goint check examples/oauth`, all models with their mutants | 0.4 s |
| `go test ./examples/oauth/codeflow -skip TestModel`, which chooses the histories and replays them | 0.5 s |
| The same without `-skip`, so also with the model in Go, and every call in every state of it | 5 s |

The servers of the test are in memory, with HTTP and TLS, but without a port. So the test does not depend on how fast the system opens one.
