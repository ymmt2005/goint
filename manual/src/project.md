# Checking a project

**`goint check` is the command for every spec that you keep, even if it is only one.**
A `goint.yaml` beside the specs lists what must come out, and `goint check` checks all of it.
So nobody has to remember which module, which properties and which flags belong to a spec, and nothing on the list is forgotten:

```bash
goint check            # the goint.yaml of this directory
goint check specs      # that of another one
goint check ./...      # every goint.yaml below this directory
```

Here is the one of the ticket shop:

```yaml
{{#include ../examples/checked/goint.yaml}}
```

<!-- in checked -->
```console
$ goint check
[ok] tickets: holds (9 states)
[ok] tickets: mutant "a payment does not look for a seat" breaks neverOversold (9 states)
2 of 2 checks came out as they must
```

The first line of the file lets your editor explain and complete the keys, if it has a plugin for YAML.
[goint.yaml](goint-yaml.md) lists them all.

## Models

A model is a module that must hold:

- every invariant is true in every state
- some state reaches each observation. This is stricter than `goint verify`, which only warns
- each [temporal property](temporal.md#in-a-project) that `temporal` names holds

## Mutants

An invariant that is always true looks the same as one that checks something.
A **mutant** shows that it does its work: a small, deliberate mistake, in a comment above the code that it changes.
`goint check` makes the mistake in a copy of the spec, and the invariant or the temporal property must notice.
[Mutants](mutants.md) says how to write good ones.

## Variants

Sometimes you want to keep a worse design, to show why you did not choose it.
Such a variant is a module of its own, and `breaks` says which invariants or temporal properties it must break:

```yaml
models:
  - module: shop
  - module: shop_without_second_look
    breaks: neverOversold
    keeps: nobodyPaysTwice
```

`keeps` lists those that must hold all the same.

## What the list lacks

`goint check` fails if something is not checked, although each check on the list is fine:

- a module with an `init`, a `step` and something to check is not on the list. A temporal property alone does not count, since only the list says which ones must hold
- no mutant and no variant breaks an invariant, or a temporal property that must hold
- no model checks a mutant
- with `./...`, a `.qnt` file is used by nothing

So with `./...`, nobody can add a spec and forget to check it.

## While you work

`--run` checks only what matches a regular expression:

<!-- in checked -->
```console
$ goint check --run 'does not look'
[ok] tickets: mutant "a payment does not look for a seat" breaks neverOversold (9 states)
1 of 1 checks came out as they must
```

[examples/oauth](https://github.com/ymmt2005/goint/tree/main/examples/oauth) is a larger project: models of OAuth 2.1 and OpenID Connect with an attacker, and their mutants.
