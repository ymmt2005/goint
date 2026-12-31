# goint.yaml

`goint check` and `goint generate` read this file.
[Checking a project](project.md) introduces it with an example.

The modules in it are those of the `.qnt` files in the same directory.
A file with another name works, too, if you give it to the command.

For help in your editor, start the file with this line, which most plugins for YAML know:

```yaml
# yaml-language-server: $schema=https://raw.githubusercontent.com/ymmt2005/goint/main/goint.schema.json
```

This is the schema of the newest goint, also of one that is not released yet.
For that of your version, write its tag in place of `main`, such as `v0.4.0`.

## The file

At least one of the two keys must be there.

<!-- keys of list -->
| Key | | Meaning |
|---|---|---|
| `models` |  | The modules to check. Without breaks and keeps, everything in a module must hold: all its invariants are true in every state, and some state reaches each of its observations. This leaves out what the module imports with a prefix, as in import X as x. |
| `testdata` |  | The data that the specs give to tests. goint generate writes a file for each entry. https://ymmt2005.github.io/goint/data-files.html describes them. |

## A model

<!-- keys of model -->
| Key | | Meaning |
|---|---|---|
| `module` | Required | The Quint module. It can be there more than once, with another init or step. |
| `init` |  | The initial action. The default is init. |
| `step` |  | The action of a step. The default is step. |
| `temporal` |  | One or more temporal properties that must hold, too. goint checks no others, since many definitions with this name are only assumptions. |
| `breaks` |  | One or more invariants that must each be false in some state, or temporal properties that must be false. This is for a variant of a design, such as one without a defense, to show what the defense is for. |
| `keeps` |  | One or more invariants that must be true in every state, or temporal properties that must hold, although this is a variant of a design. The other invariants of the module do not matter. |

`breaks` and `keeps` cannot be together with `temporal`. A variant names the temporal properties that must hold in `keeps`.

[Mutants](mutants.md) are not in this file, but in comments of the specs.
Older versions of goint had [a key for them](mutants.md#mutants-in-gointyaml).

## Test data

<!-- keys of data -->
| Key | | Meaning |
|---|---|---|
| `module` | Required | The Quint module. For cases, it defines pure val cases. For histories, it has the actions init and step, or historyInit and historyStep if the test needs others. |
| `histories` |  | true for histories, which are runs with the state after each step. The default is cases, which are inputs with their answers. |
| `maxSteps` |  | How many steps all histories of the module together can have. The default is 100000. If they need more, goint writes what fits and says how much is missing. Without this key, that is a warning. It is an error if there is no room for each fact and each mutant once. A module with a variable kind cannot have this key. |
| `maxStates` |  | How many states goint visits to choose the histories. If the module has more, they are random runs with maxSteps steps in all, or 40000, and what happens only in other runs is not tested. Without this key, goint first searches up to the limits of its flags --max-states and --max-memory. A module with a variable kind has no random runs. |
| `out` | Required | The path of the file to write, from the root of the repository and with slashes. It ends in .json. A name in it has only the characters A-Z a-z 0-9 . _ - and does not end in a dot. No other entry has the same one, or one that differs only in the case of letters. |

[Data files](data-files.md) says what the module must define, and has the format of the file. [Working with histories](histories.md) explains the limits.
