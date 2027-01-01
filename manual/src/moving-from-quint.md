# Moving from Quint

goint reads your specs as they are.
It takes the flags of the commands of Quint that say what to check, so most calls only need another name.

| Quint | goint |
|---|---|
| `quint verify --backend=tlc spec.qnt` | `goint verify spec.qnt`. It needs no Java, Apalache or TLC |
| `quint run spec.qnt` | `goint run spec.qnt` |
| `quint run --mbt --out-itf=... spec.qnt` | [`goint generate`](#in-place-of-quint-run---mbt), with a `goint.yaml`. In Go, `mbt.Spec` in the test is enough |
| `quint test spec.qnt` | `goint test spec.qnt` |
| `quint typecheck spec.qnt` | `goint typecheck spec.qnt` |
| `quint verify --backend=apalache` | Stay with Quint. goint does no symbolic checking |
| `quint verify --backend=tlc --temporal p spec.qnt` | `goint verify --temporal p spec.qnt` |
| `quint repl`, `quint compile`, `quint parse`, `quint docs` | Stay with Quint |

**For the specs of a project, use [`goint check`](project.md)** in place of `goint verify`.
You write the modules and the temporal properties into a `goint.yaml` once, and need no flags any more.

## What to change

- **Leave out the flags about Java and servers**, such as `--server-endpoint` and `--tlc-config`, and those about output, such as `--verbosity`, `--out` and `--hide`.
  `--n-threads` and `--mbt` are not there, either. For tests, [`goint generate`](#in-place-of-quint-run---mbt) takes the place of `--mbt`.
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
[`goint generate`](other-languages.md) also gives runs to a test, but it looks at every state first, and then chooses. goint calls these runs *histories*.
In Go, [`mbt.Spec`](go.md#histories) gives the same ones to a test, without a file.

### How to move

**1. Give the spec an end.** `quint run` stops after some steps, and goint wants to visit every state. If `goint verify spec.qnt` finishes, the spec is ready.
If not, add a limit to what grows, such as `sent < 2`. Also, `init` must allow exactly one state.

**2. Write the module into a `goint.yaml`**, in place of the flags:

```yaml
testdata:
  - module: tickets
    histories: true
    out: testdata/quint/histories.json
```

`goint generate` writes the file. `out` starts at the root of the repository.

| `quint run --mbt` | `goint generate` |
|---|---|
| `--main` | `module` |
| `--out-itf` | `out`. All runs are in one file |
| `--init`, `--step` | The actions `historyInit` and `historyStep` in the module. Without them, goint takes `init` and `step` |
| `--invariant` | Nothing. goint checks all invariants of the module |
| `--max-samples`, `--n-traces`, `--seed` | Nothing. goint chooses how many runs there are, and the same spec gives the same ones with the same version of goint |
| `--max-steps` | Nothing. `maxSteps` is something else: a limit for all runs together |

**3. Change how the test reads a step.** This is the same step in both files. Bob pays for the last ticket, while Ann is about to pay, too. In the file of Quint:

```json
{"#meta": {"index": 3},
 "mbt::actionTaken": "pay",
 "mbt::nondetPicks": {"b": {"tag": "Some", "value": "bob"}},
 "page": {"#map": [["ann", {"tag": "Paying", "value": {"#tup": []}}], ["bob", {"tag": "Done", "value": {"#tup": []}}]]},
 "sold": {"#bigint": "1"}}
```

And in that of goint:

```json
{"step": {"action": "pay", "with": {"b": "bob"}, "answer": true}, "page": {"ann": "Paying", "bob": "Done"}, "sold": 1}
```

- The action and its data are in `step`. The first state has none, and no action `init`.
- **`with` has the names of the parameters**, as in `action pay(b)`, and not those of the choices in `step`. Here, both are `b`.
- **A state only has the variables that the step has changed.** Keep the others from the state before.
- The values are [plain JSON](data-files.md), so the test needs no reader for the ITF format.

[This test in Python](other-languages.md#read-them) does all of it, and [this one in Go](go.md#histories).

**4. Say what the code must refuse and answer.** Runs of Quint cannot have this. Add [`//goint:refuses`](histories.md#what-the-code-must-refuse) above a condition and [`//goint:answer`](histories.md#what-the-code-must-answer) above the `all { ... }` of an action.
That is where the `answer` above comes from. Then delete the variables that are only for the test, such as the result of the last action.

**5. Commit the file, and check it in CI** with [`goint generate -check`](ci.md), in place of a call of `quint run --mbt` before each test.
It fails if somebody has changed the spec and not the file.

### How many mistakes they find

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
