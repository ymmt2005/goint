# OAuth models

Small models of OAuth and OpenID Connect, each with an attacker. They show how a Quint spec can say what a rule of a protocol is good for:
take the rule away, and the checker finds the attack.

| File | What it is about | Specifications |
|---|---|---|
| `code_flow.qnt` | The authorization code flow with PKCE and `iss`, the name of the server in its response. [codeflow](codeflow) tests a server and a client against it | OAuth 2.1 (draft 18), RFC 7636, RFC 9207, RFC 9700 |
| `device.qnt` | The device authorization grant. [device](device) is a port to Go, for [an experiment](../../docs/gointml.md) | RFC 8628, RFC 10027 |
| `refresh.qnt` | Refresh tokens: rotation, theft and revocation | OAuth 2.1 (draft 18), RFC 9700, RFC 7009 |
| `client_assertion.qnt` | Client authentication with a JWT | RFC 7523, RFC 10070, RFC 9101, OpenID Connect Core 1.0 |
| `jwt_grant.qnt` | The JWT bearer grant, with assertions of several identity providers | RFC 7523 |
| `dpop.qnt` | Access tokens that are bound to a key | RFC 9449 |
| `id_token.qnt` | Sign-in with an ID token | OpenID Connect Core 1.0 |
| `key_rotation.qnt` | Replacing the key that signs tokens | OpenID Connect Core 1.0 |

`goint.yaml` lists what must hold in each variant of a model, and what must fail. For example, without PKCE a forged response signs the
victim in to the account of the attacker. The specs also have mutants: each changes one rule of a design, and names the invariant that must notice.
Every invariant has a variant or a mutant that breaks it, so none of them holds for no reason.

The comments of the models use two words of Quint and TLA+. An *invariant* must be true in every state. A *ghost* is a variable that only
the invariants and observations read: it records what happened, and is not part of the protocol.

## What the models do not show

They are small, such as two people with two flows, or three assertions. They say nothing about larger cases, or about an implementation.
[codeflow](codeflow) tests one against `code_flow.qnt`.
Each protocol is on its own, so an attack that needs two of them together does not show.
Each file starts with what it leaves out and what it assumes about the attacker and the victim.

These parts have no model:

- The implicit grant and the password grant for access tokens. OAuth 2.1 leaves them out.
- Token exchange (RFC 8693). It leaves most of the policy to the server.
- Scopes, and how people decide on login and consent pages. Where that matters, the model says what it assumes.

## Running them

With goint, or with Quint and TLC. `goint check` runs everything in `goint.yaml`, and the others a single model:

```
goint check
goint verify code_flow.qnt --main=code_flow_design
goint verify code_flow.qnt --main=code_flow_no_iss --invariant=victimIsSafe
quint verify code_flow.qnt --main=code_flow_design --backend=tlc
```

`go test ./internal/conformance` runs all checks and mutants with goint, and compares the results with those of TLC in `testdata/`. After a
change here, record them again in the root directory of the repository:

```
go run ./internal/conformance/gen -quint path/to/quint -only examples
```
