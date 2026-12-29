# Moving from Quint

goint reads your specs as they are.
It takes the flags of the commands of Quint that say what to check, so most calls only need another name.

| Quint | goint |
|---|---|
| `quint verify --backend=tlc spec.qnt` | `goint verify spec.qnt` |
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
  `--n-threads` and `--mbt` are not there, either.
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

## A script that calls Quint for many models

`goint check` can replace it.
It runs all models of a repository in one process, and also says what the list lacks.
See [Checking a project](project.md).

## Both at the same time

You can run Quint and goint side by side for a while, and compare.
The two agree on the number of states as well, except where a search ends early.
