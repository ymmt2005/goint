# goint.yaml

`goint check` and `goint generate` read this file.
[Checking a whole project](project.md) introduces it with an example.

The modules in it are those of the `.qnt` files in the same directory.
A file with another name works, too, if you give it to the command.

For help in your editor, start the file with this line, which most plugins for YAML know:

```yaml
# yaml-language-server: $schema=https://raw.githubusercontent.com/ymmt2005/goint/main/goint.schema.json
```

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
| `mutants` |  | Changes that each break a rule of the model. An invariant or a temporal property must notice that, or else the model does not check the rule at all. |

A model has either `temporal` and `mutants`, or `breaks` and `keeps`, but not both: a mutant proves something only if everything holds without it. A variant names the temporal properties that must hold in `keeps`.

## A mutant

A mutant has either `old` and `new`, perhaps with `in`, or a list of `changes`.

<!-- keys of mutant -->
| Key | | Meaning |
|---|---|---|
| `name` | Required | What is wrong in the mutant, in plain words. No other mutant of the model has the same name. |
| `breaks` | Required | One or more invariants that must each be false in some state, or temporal properties that must be false. |
| `in` |  | The file to change, in the same directory. The default is the file with the module. |
| `old` |  | The text to replace. It must occur exactly once in the file. Use quotes or \|- for a text with a colon, a hash or a brace. |
| `new` |  | The text to put there. An empty one, as in '', deletes the old text. It cannot add a comment, since that could hide more than it shows. A comment of YAML, with #, can say more. |
| `changes` |  | The changes, if there are several. goint makes them in this order. |

The first of these changes two places, and the second replaces two lines:

```yaml
{{#include ../examples/tickets/more-mutants.yaml}}
```

<!-- in tickets -->
```console
$ goint check more-mutants.yaml
[ok] tickets: holds (9 states)
[ok] tickets: mutant "nobody looks for a seat" breaks neverOversold (9 states)
[ok] tickets: mutant "a buyer pays again and again" breaks neverOversold (10 states)
3 of 3 checks came out as they must
```

YAML gives a meaning to some characters.
Put a text into quotes if it has a colon, a hash or a brace.
For several lines, use `|-`.
YAML then takes the spaces before the first line away from all lines.
So give each further line the spaces that it has in the spec, as here, where the text begins in the middle of a line.

## Test data

<!-- keys of data -->
| Key | | Meaning |
|---|---|---|
| `module` | Required | The Quint module. For cases, it defines pure val cases. For histories, it has the actions historyInit and historyStep and a variable kind. |
| `histories` |  | true for histories, which are runs with the state after each step. The default is cases, which are inputs with their answers. |
| `out` | Required | The path of the file to write, from the root of the repository and with slashes. It ends in .json. A name in it has only the characters A-Z a-z 0-9 . _ - and does not end in a dot. No other entry has the same one, or one that differs only in the case of letters. |

[Data files](data-files.md) says what the module must define, and has the format of the file.
