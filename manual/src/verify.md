# Checking every state

`goint verify` visits every state that a spec can reach, and checks the invariants in each one.
If it says `[ok]`, no order of steps breaks them.

This command is for a new spec, for a single question, or for a file with the trace.
For a spec that you keep, write a [goint.yaml](project.md), and use `goint check`. It does the same for each model, and is stricter.

## Which module, and which rules

A file can have several modules.
goint takes the only one, or the one with the name of the file.
Use `--main` for another one.

Without more flags, goint checks what the module itself declares:

- each **`invariant`** must be true in every state
- each **`observation`** should be true in some state. If none is, goint warns

This includes definitions that the module imports without a prefix.
You can also give the rules on the command line, as names or as whole expressions:

<!-- in tickets -->
```console
$ goint verify tickets.qnt --invariants neverOversold 'sold >= 0'
[ok] No violation found (9 states, up to 4 steps, 700µs)
Checked invariants: neverOversold, sold >= 0
Reached observations: soldOut
```

`--init` and `--step` name other actions than `init` and `step`.

`--temporal` checks what an invariant cannot say, such as that every request gets an answer.
[What must happen at some time](temporal.md) explains it.

## Reading a counterexample

If an invariant is false in some state, goint shows a shortest way to one.
[Your first check](first-check.md#check-it) has an example.

- **State 0** has every variable.
- **The other states** show only what changed, also deep inside a value: `page.get("ann"): Choosing -> Paying`.
- **Lines with `>`** are the actions that made the step, with their arguments, and the values that `nondet` picked.
- **The last state** comes once more in full.

Start at the end: look at the last state, see why the rule is false, and go back to the step where it went wrong.

## Finding a way to something

An observation can also be a question: *can this happen, and how?*
With `--observation`, goint stops at the first state where the expression is true, and shows the way.
Can Bob get the only ticket?

<!-- in tickets -->
```console
$ goint verify tickets.qnt --observation 'sold == 1 and page.get("bob") == Done'
State 0
  sold = 0
  page = Map("ann" -> Choosing, "bob" -> Choosing)

State 1
  > b = "bob"
  > choose(b = "bob")
  page.get("bob"): Choosing -> Paying

State 2
  > b = "bob"
  > pay(b = "bob")
  sold: 0 -> 1
  page.get("bob"): Paying -> Done

State 2 in full
  sold = 1
  page = Map("ann" -> Choosing, "bob" -> Done)

[observed] sold == 1 and page.get("bob") == Done: true after 2 steps

Stopped there (6 states, up to 2 steps, 400µs)
Checked invariants, but only up to there: neverOversold
```

If no state is like that, goint says `[not observed]`, and the exit code is 1.

## Results

| Word | Meaning | Exit code |
|---|---|---|
| `[ok]` | Every invariant is true in every state, and each `--temporal` property holds | 0 |
| `[observed]` | The `--observation` is reached | 0 |
| `[not observed]` | No state reaches the `--observation` | 1 |
| `[violation]` | An invariant is false in some state, or a `--temporal` property for some behavior | 1 |
| `[incomplete]` | The search stopped at a limit, and found nothing before. See [Large models](large-models.md) | 3 |
| `[failure]` | There is no answer: the spec has a mistake, such as a missing key of a map, or a `--temporal` property is [too large](troubleshooting.md#the-temporal-property-is-too-large) | 2 |

The exit codes and the words in brackets stay the same in later versions.
The rest of the output can change, so scripts should not read it.

Do read the warnings of an `[ok]`.
They say if something was not checked, if no step was possible, or if no state reaches an observation.

## A file for other tools

`--out-itf trace.json` also writes the trace in the [Informal Trace Format](https://apalache-mc.org/docs/adr/015adr-trace.html), which other tools of Quint can read.
