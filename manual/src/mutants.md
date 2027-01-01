# Mutants

**A mutant is a small, deliberate mistake in a spec.**
`goint check` makes it in a copy of the spec, and an invariant or a temporal property must notice.

It is a comment above the code that it changes, so whoever changes a rule sees its mutants:

```quint
{{#include ../examples/checked/tickets.qnt:pay}}
```

goint takes out the code after `//@-`, and puts in the code after `//@+`. Then the property after `//@breaks` must be false:

<!-- in checked -->
```console
$ goint check
[ok] tickets: holds (9 states)
[ok] tickets: mutant "a payment does not look for a seat" breaks neverOversold (9 states)
2 of 2 checks came out as they must
```

Why is that worth it?
An invariant that is always true looks the same as one that checks something.
It can be true since somebody mistyped it, or since the spec never gets to the interesting state.
A mutant shows that the invariant does its work.

**A good mutant takes away one protection**: a check that somebody could forget in the real code, or a limit that is off by one.
Write one for each rule that matters, and give it a name that says what is wrong.

If the code after `//@-` is not in the next line any more, goint says so. So a mutant cannot go stale without notice.
[Histories](histories.md#mutants) for tests of code use mutants, too.

## The lines

| Line | | Meaning |
|---|---|---|
| `//goint:mutant NAME` | Required | Begins a mutant. The name says in plain words what is wrong. No other mutant in the file has the same one. |
| `//@model MODULE` |  | The [model](#the-model) that must notice, if there are several. |
| `//@breaks PROPERTY, ...` | Required | One or more invariants that must each be false in some state, or temporal properties that must be false. |
| `//@- CODE` | Required | The code that the mutant takes out. It can be several lines. |
| `//@+ CODE` |  | The code that it puts there. It can be several lines, too. Without it, the mutant only takes out. |

**`//goint:` begins something, and `//@` belongs to it.**
The lines follow each other directly, in this order, and each is alone on its line.
Leave a blank line after a mutant if an ordinary comment follows, and before one, so that it is easier to read.

`//@-` is a part of the next line with code, or begins there and goes on in the lines below.
It can be a few words, but they must be there only once in that line.
Spaces do not matter, and comments in the spec do not either.

Several mutants can stand above the same line.
A mutant can also stand above the comment of a definition, so that this one stays next to it.
If a mutant takes out a condition with [`//goint:refuses`](histories.md#what-the-code-must-refuse), that comment is gone, too.
This is also true for each such comment between the lines that it replaces. So give `//@-` only the code that changes: otherwise, a step that the code must refuse notices the mutant just because the comment is missing.
If a mutant puts something else than a condition there, the comment means nothing.
But the names in a `//goint:answer` must still be there. If the mutant has no use for such a definition any more, let it stay in the spec.

## Several lines

A mutant can replace several lines at once:

```quint
{{#include ../examples/mutants/tickets.qnt:pay}}
```

<!-- in mutants -->
```console
$ goint check
[ok] tickets: holds (9 states)
[ok] tickets: mutant "a buyer pays again and again" breaks neverOversold (10 states)
2 of 2 checks came out as they must
```

## A rule in two places

A mutant changes only one place.
Sometimes two places protect the same rule, so that a mutant of one of them breaks nothing.
Then add a constant that switches both off, and a [variant](project.md#variants) with it.

For example, a server can ignore a missing code challenge when it issues a code, and again when it exchanges the code for a token.
Either check alone is enough. So [`code_flow.qnt`](https://github.com/ymmt2005/goint/blob/main/examples/oauth/code_flow.qnt) has a constant `PKCE_OPTIONAL` for both,
and the variant `code_flow_pkce_optional` shows the attack.

## The model

`goint check` checks a mutant with a model from the [`goint.yaml`](goint-yaml.md) in the directory of the spec:
one that must hold, that has the module of the mutant in it, and that has the property.

Mostly, there is only one, and you need to say nothing.
If there are several, goint does not guess, and asks for a line such as `//@model shop_with_three_seats`.

If the list has this module several times, with another `init` or `step`, the first one of them must notice.
If a mutant needs another one, give that one a module of its own.

## No mutant is lost

A mutant that does nothing would look like one that is fine. So these are errors:

- a word after `//goint:` that goint does not know, also in another form, such as `// goint:mutant`. Besides `mutant`, it knows [`refuses` and `answer`](choosing-histories.md#refusals-and-answers)
- a `//@breaks`, `//@model`, `//@-` or `//@+` without a mutant right above it, and any other comment within a mutant
- old code that is not there any more, or twice, and new code that is no Quint
- a string that goes over several lines, since nobody sees the spaces and line ends in it
- a mutant that no list checks

`goint check` looks at the specs next to each list. A mutant in a file that they import from another directory belongs to a list there.
With `./...`, goint looks at all directories, also those without a list.
`goint typecheck`, `goint generate` and `mbt.Spec` look at the form of the mutants, so an editor or a hook that calls `goint typecheck` finds most mistakes at once.
[Histories](choosing-histories.md#which-steps-they-have) for a test have a step that notices each mutant, if the design has such a step.
`goint verify`, `goint run` and `goint test` ignore them, so that you can try a change without repairing its mutants first.

To turn a mutant off for a while, put it between `/*` and `*/`.

## Mutants in goint.yaml

Before goint 0.4.0, mutants were in the `goint.yaml`, below `mutants`. Since 0.5.0, `goint check` and `goint generate` refuse such a file.

This program writes the mutants of the lists that you name as comments into the specs:

```bash
go run github.com/ymmt2005/goint/cmd/mutants-to-comments@v0.4.0 specs/goint.yaml
```

- It changes the specs, so commit them before. Look at the result with `git diff`.
- It makes sure that each mutant is the same change as in the list.
- If a comment cannot do the same, it says why. One reason is that a mutant has several changes. Make it one change of several lines, or see [A rule in two places](#a-rule-in-two-places). Another is that a list has the module with another `init` or `step`, too.
- If a directory has several lists, name all of them in one call. Only then does the program know when a mutant needs a `//@model`, or when a comment cannot do the same.

It does not change the lists. Each line with `left:` names a mutant that you must write by hand. Once none is missing, delete the key `mutants` in the lists yourself.
At its end, the program says that `goint check` names the mutants that are still in a list. Only goint 0.4.0 does that. Newer versions refuse the whole list. If you still want the comments of the list, keep them as normal comments in the spec.
