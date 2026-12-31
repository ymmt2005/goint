# Testing an OAuth server and client against a model

`server.go` is a small authorization server, and `client.go` an app that people sign in to with it. The test sends them requests over HTTPS, also those of an attacker, and compares what happens with
[the model of the authorization code flow](../code_flow.qnt).

```
goint check examples/oauth            # is the design right?
go test ./examples/oauth/codeflow     # do the server and the client follow it?
```

| File | What it is for |
|---|---|
| `../code_flow.qnt` | The design, with an attacker. It knows nothing about this test |
| `code_flow_histories.qnt` | Runs of the design, and [what the server and the client must refuse](https://ymmt2005.github.io/goint/go.html#what-the-code-must-refuse) |
| `codeflow_test.go` | Makes each step happen, and compares |

The test plays the part of the world around the code: the browsers of the victim and of the attacker, and a server of the attacker, which keeps everything that it gets. After each step, it compares with the
model who has a token for whose account, and what the attacker knows. It also looks at who is signed in to the app in each browser.

`go test -v` says that no step can notice some mutants of the design. These take a check away, so they only allow more. But `code_flow_histories.qnt` says itself what must be refused, so they do not change it.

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
| `goint check examples/oauth/codeflow`, which visits all 28,775 states of `code_flow_histories.qnt` | 0.04 s |
| The same with `quint verify --backend=tlc`, Quint 0.35.1 | 11 s |
| `go test ./examples/oauth/codeflow`, which also chooses the histories and replays them | 1.9 s |

The servers of the test are in memory, with HTTP and TLS, but without a port. So the test does not depend on how fast the system opens one.
