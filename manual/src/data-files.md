# Data files

`goint generate` writes the test data of a spec as JSON. This page has the format of these files, and what a spec must have for them.
[Testing code against a spec](testing-code.md) introduces cases and histories, and [Tests in other languages](other-languages.md) reads them with an example.
For tests in Go, the package [mbt](https://pkg.go.dev/github.com/ymmt2005/goint/mbt) reads these files or the spec itself, so you need not know the format.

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
[{"sent": 1, "wrong": 0},
 {"step": {"action": "enter", "with": {"what": "guess"}, "answer": "Wrong"}, "wrong": 1},
 {"step": {"action": "enter", "with": {"what": "guess"}, "answer": "Wrong"}, "wrong": 2}],
[{"sent": 1, "wrong": 0},
 {"step": {"action": "send", "with": {}}, "sent": 2}]
]}
```

`cases` is the value of the definition.

`histories` is a list of histories. A history is a list of objects:

- **The first one is the initial state**, with every variable of the module.
- **Each other one is a step.** It has the variables that the step changed, and the key `step`.
- **`step` has the name of the `action`, and its data in `with`.** [What a step is](choosing-histories.md#what-a-step-is) has the rules for both.
- **`refused`** is there if the code must refuse the step, and has the reasons. Then nothing changes. If a `nondet` has nothing to choose from after the condition that refuses the step, `with` lacks this choice. In Go, give its field the option `omitzero`.
- **`answer`** is there if the step has [an answer](choosing-histories.md#refusals-and-answers).

This is a refused step of the shop:

```json
{"step": {"action": "pay", "with": {"b": "bob"}, "refused": ["wrong page"]}}
```

A variable has the name of its declaration, without the names of modules or instances. If two variables have the same name, or one has the name `step`, goint refuses to write the file.

If the histories are [random runs](choosing-histories.md#if-the-model-is-too-large), the object has the key `sample`, too, such as `"sample": {"from": 6380}`. The number says from how many runs goint chose.
If pairs of facts are missing because of [the limit](choosing-histories.md#the-limit), it has the key `missing`, such as `"missing": {"pairs": 31595, "of": 80400}`. Otherwise, a file has none of these keys.

Files of goint before 0.4.0 do not say what a step did. If the first state of a history has a `step` there, it is a variable.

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
- `refused` and `answer` are only in the file if the spec has the comments for them. So a file from an older spec stays as it was.
- A file is the same on every system, unless the memory decides [whether a model is too large](choosing-histories.md#if-the-model-is-too-large).
- Another version of goint can choose other histories for the same spec. They still follow [the rules](choosing-histories.md#which-steps-they-have).

## What a module provides

**Cases:** a definition `pure val cases`. Its value is usually a table, such as a set of records:

```quint
pure val cases = tuples(Set(Open, Used), Set(true, false)).map(((s, right)) => { state: s, right: right, want: decide(s, right) })
```

A set, a list and a map are tables, and each element or entry is a case. Several tables can stand side by side in a record, also with values that are no tables, such as a limit that the code has,
too. No table may be empty, since a test would then test nothing, and nobody would notice. In a case, everything is allowed: an empty set can be an answer.

**Histories:** the actions `init` and `step`. The histories are then runs of the design itself. `init` must allow exactly one state.
If a test needs others than the design, define `historyInit` and `historyStep`. If one of these is there, goint takes them, and needs both.

goint visits every state, and checks the invariants of the module on the way. If one is false, there are no histories. An invariant that an import hides or gives a prefix, as in
`import design as d`, is not checked, and `goint generate` names it. A model in `goint.yaml` should check it. The limits are those of `goint verify`, and that on the memory
also covers the histories themselves.

## `goint generate`

The key `testdata` of a `goint.yaml` lists the files. `out` is a path from the root of the repository, which is the nearest directory with a `.git`, or `--root`.

```yaml
testdata:
  - module: login_cases
    out: examples/login/testdata/quint/cases.json
  - module: login_design
    histories: true
    out: examples/login/testdata/quint/histories.json
```

[`goint.yaml`](goint-yaml.md#test-data) has the rules for `out`, so that every system can have the file.
goint runs no other programs. So it refuses an entry with the key `program`, which the list of another tool can have.

The list can also have `models`, which `goint check` checks.

`goint generate ./...` writes the files of all lists in a repository. `goint generate -check ./...` writes nothing, and fails if a file is not up to date. Run it in CI: a test that reads a file
cannot know that the spec has changed.

`goint check` does not check the entries of `testdata`, and they do not have to be models. But an invariant or an observation needs a model, also if it is in a module that is only for histories. If that has `historyInit` and `historyStep`,
the model has `init: historyInit` and `step: historyStep`, and a mutant that breaks the invariant.

GitHub shows such files in every pull request, unless a `.gitattributes` says that they are generated, such as with `**/testdata/quint/*.json linguist-generated`.

### Limitations

- goint does not know a file that it wrote for an entry that is gone. Delete the file with the entry, since a test that still reads it would pass for ever.
- goint writes through symbolic links. If two entries lead to one file that way, both are written, and then `-check` fails.
- A string that goes over two lines of a spec has the line ends that Git gives the spec, as in Quint. If a spec has one, put `*.qnt text eol=lf` into `.gitattributes`.
- An entry of a repository can lead into another repository in it. goint does not notice if both write the same file. `-check` does, if it sees both.
