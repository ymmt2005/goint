# Data files

This page has the exact rules for the test data that a spec gives. [Testing Go code against a spec](go.md) and [Testing code in other languages](other-languages.md) introduce it with an example.

There are two kinds:

| | What it is | What it is for |
|---|---|---|
| **Cases** | Inputs with their answers | Code that decides something. The test asks the code for each input, and compares the answer |
| **Histories** | Runs of the spec, with the state after each step | Rules that hold across several steps. The test makes each step happen in the code, and compares the code with the state |

`goint generate` writes them as JSON. For tests in Go, there is also the package [mbt](https://pkg.go.dev/github.com/ymmt2005/goint/mbt), which reads these files or the spec itself, and has rules of its own. [examples/login](https://github.com/ymmt2005/goint/tree/main/examples/login) has both kinds, with a
small server and its tests.

## What a module provides

**Cases:** a definition `pure val cases`. Its value is usually a table, such as a set of records:

```quint
pure val cases = tuples(Set(Open, Used), Set(true, false)).map(((s, right)) => { state: s, right: right, want: decide(s, right) })
```

A set, a list and a map are tables, and each element or entry is a case. Several tables can stand side by side in a record, also with values that are no tables, such as a limit that the code has,
too. No table may be empty, since a test would then test nothing, and nobody would notice. In a case, everything is allowed: an empty set can be an answer.

**Histories:** the actions `historyInit` and `historyStep`, and a variable `kind`.

- `historyInit` allows exactly one state.
- `kind` says what kind of step came last. You decide what makes two steps different. With the name of the step in `kind`, the histories have each step once. With the state of the code
  in it, too, they have each step in each state.
- A variable with the step itself, such as `did`, tells the test what to do.

goint visits every state, and checks the invariants of the module on the way. If one is false, there are no histories. An invariant that an import hides or gives a prefix, as in
`import design as d`, is not checked, and `goint generate` names it. A model in `goint.yaml` should check it. The limits are those of `goint verify`, and that on the memory
also covers the histories themselves.

Together, the histories have every value that `kind` has in some state. This is the rule:

1. A history starts in the initial state.
2. It goes on to the nearest state with a value of `kind` that no history has yet, again and again, until it can reach none.
3. If a state with a new value can still be reached from the initial state, another history starts.

Of several ways of the same length, goint takes the one whose states come first in the order of their values, one variable after another by name. So the choice depends on the states and steps,
and not on how the spec writes them.

## `goint generate`

The key `testdata` of a `goint.yaml` lists the files. `out` is a path from the root of the repository, which is the nearest directory with a `.git`, or `--root`.

```yaml
testdata:
  - module: login_cases
    out: examples/login/testdata/quint/cases.json
  - module: login_histories
    histories: true
    out: examples/login/testdata/quint/histories.json
```

- The names between the slashes have only the characters `A-Z a-z 0-9 . _ -`. They do not end in a dot, and are none that Windows keeps for devices, such as `con.json`. So every system can have
  the file.
- No two entries can write the same file. Names that differ only in the case of letters count as the same, since they are one file on Windows and macOS.
- goint runs no other programs. So it refuses an entry with the key `program`, which the list of another tool can have.

The list can also have `models`, which `goint check` checks.

`goint generate ./...` writes the files of all lists in a repository. `goint generate -check ./...` writes nothing, and fails if a file is not up to date. Run it in CI: a test that reads a file
cannot know that the spec has changed.

`goint check` does not check the entries of `testdata`, and they do not have to be models. But an invariant or an observation needs a model, also if it is in a module for histories. Such a model has
`init: historyInit` and `step: historyStep`, and a mutant that breaks the invariant.

GitHub shows such files in every pull request, unless a `.gitattributes` says that they are generated, such as with `**/testdata/quint/*.json linguist-generated`.

### Limitations

- goint does not know a file that it wrote for an entry that is gone. Delete the file with the entry, since a test that still reads it would pass for ever.
- goint writes through symbolic links. If two entries lead to one file that way, both are written, and then `-check` fails.
- A string that goes over two lines of a spec has the line ends that Git gives the spec, as in Quint. If a spec has one, put `*.qnt text eol=lf` into `.gitattributes`.
- An entry of a repository can lead into another repository in it. goint does not notice if both write the same file. `-check` does, if it sees both.

## The format, version 1

A file has an object with `version`, and either `cases` or `histories`:

```json
{"version": 1, "cases": [
{"right": true, "state": "Open", "want": "SignedIn"},
{"right": true, "state": "Used", "want": {"Refused": "used"}}
]}
```

```json
{"version": 1, "histories": [
[{"did": "init", "sent": 1, "wrong": 0},
 {"did": "guess", "wrong": 1},
 {"did": "guess", "wrong": 2}],
[{"did": "init", "sent": 1, "wrong": 0},
 {"did": "send", "sent": 2}]
]}
```

`cases` is the value of the definition.

`histories` is a list of histories, and a history is a list of states, which are objects. The first state has every variable of the module except `kind`. Each other one has only those that the step
changed, so it can be empty. A variable has the name of its declaration, without the names of modules or instances. If two variables have the same name, goint refuses to write the file.

| Quint | JSON |
|---|---|
| `bool`, `str` | The same |
| `int` | A number with all its digits. Some languages lose digits after 2^53 when they read a large one |
| Set | An array with each element once. Its order is always the same for the same set, but means nothing |
| List, tuple | An array |
| Record | An object |
| Variant of a sum type | Its name, such as `"Open"`. If it carries a value, an object with the name as the only key, such as `{"Refused": "used"}` |
| Map | An object. The keys must be strings, integers, or variants without a value: `{"1": true, "2": false}`. goint refuses to write a map with other keys |

White space and the order of the keys in an object are not a part of the format. goint puts each case and each state on a line of its own, so that people can read a change.

A reader should fail if the data has a field that the test does not know, and if a field that it needs is not there. Otherwise, a change of the spec can stay unnoticed.

### What stays the same

- `version` goes up with every change that a reader could misread. A reader must refuse a version that it does not know.
- goint can add a key beside `version` without a new version. A reader must ignore one that it does not know.
- A file is the same on every system.
- Another version of goint can choose other histories for the same spec. They still have every value of `kind`.
