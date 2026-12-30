# Proofs

[docs/temporal.md](../docs/temporal.md) says why the answers of goint for temporal properties are right. Here, [Lean](https://lean-lang.org) checks these proofs. goint itself does not need any of this.

| In the document | In Lean | File |
|---|---|---|
| Lemma 1 | `Formula.steady_same` | [Formula.lean](Goint/Formula.lean) |
| Lemma 2 | `fits_trueBits`, `often_trueBits` | [Nodes.lean](Goint/Nodes.lean) |
| Lemma 3 | `Path.eval_right` | [Nodes.lean](Goint/Nodes.lean) |
| Theorem 1 | `solution_iff_path` | [Nodes.lean](Goint/Nodes.lean) |
| Theorem 2 | `no_witness` | [Witness.lean](Goint/Witness.lean) |
| Theorem 4 | `property_holds` | [Checker.lean](Goint/Checker.lean) |
| Theorem 5 | `Formula.always_settled`, `Formula.eventually_settled`, `Formula.settled` | [Graph.lean](Goint/Graph.lean) |

Theorems 3, 6 and 7 are not here.

## What this shows, and what it does not

Lean checks each step of a proof. It cannot know whether the definitions say what the document means. For Theorem 4, these are to be read with care, and everything else follows from them:

- `Formula.holds` in [Formula.lean](Goint/Formula.lean): when a formula is true.
- `Graph`, `Behavior` and `Holds` in [Graph.lean](Goint/Graph.lean): what a behavior is, and when a property holds.
- `Accepted` and `Numbered` in [Checker.lean](Goint/Checker.lean), and what they use: do they allow all that the checker of goint accepts? They are the section "The checks" of the document.

**The proofs are about the rules, and not about the Go code.** The checker in `internal/temporal` could still differ from the rules by mistake. Its tests look for that. What comes before the checker is not here either. The end of the section "The checks" says what that is, such as the way from a property in Quint to a formula.

## Working on the proofs

[aqua](https://aquaproj.github.io) installs Lean, which takes about 3 GB:

```sh
cd proofs
export AQUA_POLICY_CONFIG=$PWD/aqua-policy.yaml
aqua install
lake build --wfail
```

The build fails if a proof has a gap or a mistake, or if a theorem uses an unusual axiom. [Goint.lean](Goint.lean) imports all other files, also a new one.
