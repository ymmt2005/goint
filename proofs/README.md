# Proofs

[docs/temporal.md](../docs/temporal.md) says why the answers of goint for temporal properties are right. Here, [Lean](https://lean-lang.org) checks these proofs. goint itself does not need any of this.

| In the document | In Lean | File |
|---|---|---|
| Lemma 1 | `Formula.steady_same` | [Formula.lean](Goint/Formula.lean) |
| Lemma 2 | `fits_trueBits`, `often_trueBits` | [Nodes.lean](Goint/Nodes.lean) |
| Lemma 3 | `Path.eval_right` | [Nodes.lean](Goint/Nodes.lean) |
| Theorem 1 | `solution_iff_path` | [Nodes.lean](Goint/Nodes.lean) |
| Theorem 2 | `no_witness` | [Witness.lean](Goint/Witness.lean) |
| Theorem 3 | `always_an_answer` | [Search.lean](Goint/Search.lean) |
| Theorem 4 | `property_holds` | [Checker.lean](Goint/Checker.lean) |
| Theorem 5 | `Formula.always_settled`, `Formula.eventually_settled`, `Formula.settled` | [Graph.lean](Goint/Graph.lean) |
| Theorem 6 | `goint_answers`, see [below](#the-turns) | [Turns.lean](Goint/Turns.lean) |
| Theorem 7 | `covers_right`, see [below](#the-turns) | [Covers.lean](Goint/Covers.lean) |
| Theorem 8 | `Finite.merge_right` | [Conditions.lean](Goint/Conditions.lean) |

[docs/gointml.md](../docs/gointml.md) is a draft of a language for models, and an experiment. [The definition of what a model means](Goint/Model) is here, and only here. The document has a list of what is proved.

## The checker

For Theorem 4, [Checker.lean](Goint/Checker.lean) has the checker of a proof as a program, `accepts`. The theorem says that a property holds if this program accepts a proof. So nobody has to compare its rules with the document. Only these are to be read with care:

- `Formula.holds` in [Formula.lean](Goint/Formula.lean): when a formula is true.
- `Graph`, `Behavior` and `Holds` in [Graph.lean](Goint/Graph.lean): what a behavior is, and when a property holds.
- `Finite.graph` in [Checker.lean](Goint/Checker.lean): the graph that some data stands for.

goint gives its checker the property after it has put [conditions with the same value](Goint/Conditions.lean) together. By Theorem 8 and `merged_property_holds`, the property that was there before holds as well.

**The proofs are about this program, and not about the Go code.** But a [test](../internal/temporal/lean_test.go) gives the same properties and proofs to both, right and wrong ones, through [Main.lean](Main.lean). Both must put the same conditions together. After each step, both must say the same about what is left to show, or that the step is wrong. Only proofs that list a mark twice are left out: the two count such a mark differently, and the search never makes one. The checker of a loop is not here, and neither is what comes before the checkers, such as the way from a property in Quint to a formula. The end of the section "The checks" in the document has a list.

## The turns

For Theorem 6, [Turns.lean](Goint/Turns.lean) has a model of the rounds, written by hand. Nothing compares it with the Go code. It has no pauses, no limit for the memory, no turn that is left out, and the last way that is left begins again in each round. The tests of the search in Go try all of this with the real code.

Theorem 7 says when a turn can be left out. [Covers.lean](Goint/Covers.lean) has the function that decides this, `Way.covers`, and a test compares it with the Go code for all inputs. The theorem is about every search that makes the notes of the document. Lean cannot know whether the search of goint does. `TestCovers` tries this with the real search. `no_other_end` says what goint needs to leave out all turns of a way: none of them can have another end.

## Working on the proofs

[aqua](https://aquaproj.github.io) installs Lean, which takes about 3 GB:

```sh
cd proofs
export AQUA_POLICY_CONFIG=$PWD/aqua-policy.yaml
aqua install
lake build --wfail
```

The build fails if a proof has a gap or a mistake, or if a theorem uses an unusual axiom. It also fails if [Goint.lean](Goint.lean) does not import a new file in `Goint`, directly or through another one.

This compares the programs here with the Go code. Without the variable, the tests do nothing:

```sh
cd ..
GOINT_LEAN=$PWD/proofs/.lake/build/bin/checker go test -count=1 -run TestLean ./internal/temporal/...
```

To change a rule of the checker, begin with the document and its proof here. Then change the Go code. Until both are the same again, the comparison fails, even if only the order of what is left to show differs.
