# Moving from Quint

goint reads your specs as they are.
It takes the flags of the commands of Quint that say what to check, so most calls only need another name.

| Quint | goint |
|---|---|
| `quint verify --backend=tlc spec.qnt` | `goint verify spec.qnt`. It needs no Java, Apalache or TLC |
| `quint run spec.qnt` | `goint run spec.qnt` |
| `quint test spec.qnt` | `goint test spec.qnt` |
| `quint typecheck spec.qnt` | `goint typecheck spec.qnt` |
| `quint verify --backend=apalache` | Stay with Quint. goint does no symbolic checking |
| `quint verify --backend=tlc --temporal p spec.qnt` | `goint verify --temporal p spec.qnt` |
| `quint repl`, `quint compile`, `quint parse`, `quint docs` | Stay with Quint |

**For the specs of a project, use [`goint check`](project.md)** in place of `goint verify`.
You write the modules and the temporal properties into a `goint.yaml` once, and need no flags any more.

## What to change

- **Leave out the flags about Java and servers**, such as `--server-endpoint` and `--tlc-config`, and those about output, such as `--verbosity`, `--out` and `--hide`.
  `--n-threads` and `--mbt` are not there, either. For tests, there is [something better](#in-place-of-quint-run---mbt).
  `--out-itf` works, also for `goint verify`.
- **Write `observation` in place of `--witnesses`**, which is deprecated in Quint, too.
- **Look at the exit codes in your scripts.**
  Quint gives 1 for everything that goes wrong.
  goint gives 1 if a rule is broken, 2 if there is no answer, such as for a mistake in the spec, and 3 if the search stopped at a limit.
- **Expect goint to refuse calls that check nothing.**
  Quint says `[ok]` for a module without invariants.
  goint wants `--no-invariant` for that.
- **Do not reuse seeds.** The same `--seed` gives other random choices than in Quint.

## What can come out differently

For normal specs, the results are the same.
goint is [compared with Quint and TLC](https://github.com/ymmt2005/goint#does-it-give-the-same-results-as-quint) on thousands of specs.
[Differences from Quint](differences.md) has the exceptions that you could meet.

## In place of `quint run --mbt`

`quint run --mbt` makes random runs of a spec and adds the action and the choices of each step, so that a test can repeat them.
[`mbt.Spec`](go.md#histories) and [`goint generate`](other-languages.md) also give runs to a test, but they look at every state first, and then choose.

We put 11 mistakes, one at a time, into the Go code of [examples/oauth/codeflow](https://github.com/ymmt2005/goint/tree/main/examples/oauth/codeflow), an OAuth server and its client:

| Runs | Steps | Mistakes found |
|---|--:|--:|
| goint | 648 | 9 |
| `quint run`, with each of 3 seeds | 1,700 | 8 |
| `quint run`, with each of 3 seeds | 10,000 | 8 |

- **Random runs repeat what is common, and reach what is rare only by luck.** The one that they never found is a server that issues no more codes after three tokens.
- **goint can say what is missing.** A random run that never came to a situation says nothing about it.
- **goint can also try what the code must refuse**, if a comment [says so](histories.md#what-the-code-must-refuse). Runs of Quint have only what the spec allows. For this comparison, we wrote the refusals into the spec as steps of their own.
- **For a small spec, there is no difference.** In [examples/login](https://github.com/ymmt2005/goint/tree/main/examples/login), some hundred random steps find the same mistakes.
- Two of the mistakes need something that the model leaves out, so no run of it can find them.
- **In large models, random runs are strong.** We compared both in [real systems](choosing-histories.md#why-these-steps).

[Working with histories](histories.md#if-you-come-from-quint) says what else is different, also for users of [Quint Connect](histories.md#if-you-use-quint-connect).
For a model that is too large to visit every state, goint [chooses from random runs](choosing-histories.md#if-the-model-is-too-large) itself.

## A script that calls Quint for many models

`goint check` can replace it.
It runs all models of a repository in one process, and also says what the list lacks.
See [Checking a project](project.md).

## Both at the same time

You can run Quint and goint side by side for a while, and compare.
The two agree on the number of states as well, except where a search ends early.
