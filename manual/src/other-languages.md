# Testing code in other languages

`goint generate` writes the cases and histories of a spec as JSON.
A test in any language can read them.
If you have not seen what these are, read [Cases](go.md#cases) and [Histories](go.md#histories) first, which do not need Go to understand.

## Write the files

`testdata` in `goint.yaml` says which module gives which file.
The paths start at the root of the repository:

```yaml
{{#include ../examples/tickets/goint.yaml:5:}}
```

This example is in the directory [`manual/examples/tickets`](https://github.com/ymmt2005/goint/tree/main/manual/examples/tickets) of goint's own repository.
If your specs are in the root of yours, write `out: testdata/quint/prices.json`.

`goint generate` writes the files, and makes the directories for them.
Commit the files, so that the tests need no goint.

The file with the cases:

```json
{{#include ../examples/tickets/testdata/quint/prices.json}}
```

And that with the histories:

```json
{{#include ../examples/tickets/testdata/quint/histories.json}}
```

The first state of a history has every variable.
Each other one has only those that changed, and `step` with what happened: the name of the action in the spec, and its data.
If the shop must refuse the call, `refused` has the reasons, and nothing changes. `answer` is what the shop must answer.
[Working with histories](histories.md) says how the spec gives both.

## Read them

This is the test in Python, with nothing but its standard library.
The shop is in [`tickets.py`](https://github.com/ymmt2005/goint/tree/main/manual/examples/tickets/tickets.py):

```python
{{#include ../examples/tickets/test_tickets.py}}
```

These things matter in any language:

- **Check `version`.** The format can only change with another number.
- **Keep the state, and put the changes of each step into it.** Here, `want.update(changes)` does that.
- **Fail for a step or a field that you do not know.** Otherwise a new one in the spec would go untested.
- **Fail if the code does something that it must refuse.** A test that ignores `refused` would miss that.

## Keep them up to date

A test cannot know that somebody changed the spec.
So let CI check it:

<!-- in tickets -->
```console
$ goint generate -check
[ok] manual/examples/tickets/testdata/quint/prices.json: 12 cases, up to date
[ok] manual/examples/tickets/testdata/quint/histories.json: 8 histories with 42 steps, from 9 states, up to date
```

It writes nothing, and fails if a file is not what the spec gives now.

[Data files](data-files.md) describes the format, and what stays the same in later versions.
