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

## The checker

For Theorem 4, [Checker.lean](Goint/Checker.lean) has the checker of a proof as a program, `accepts`. The theorem says that a property holds if this program accepts a proof. So nobody has to compare its rules with the document. Only these are to be read with care:

- `Formula.holds` in [Formula.lean](Goint/Formula.lean): when a formula is true.
- `Graph`, `Behavior` and `Holds` in [Graph.lean](Goint/Graph.lean): what a behavior is, and when a property holds.
- `Finite.graph` in [Checker.lean](Goint/Checker.lean): the graph that some data stands for.

**The proofs are about this program, and not about the Go code.** But a [test](../internal/temporal/lean_test.go) gives the same proofs to both, right and wrong ones, through [Main.lean](Main.lean). After each step, both must say the same about what is left to show, or that the step is wrong. What comes before the checker, such as the way from a property in Quint to a formula, is not here. The end of the section "The checks" in the document has a list.

## Working on the proofs

[aqua](https://aquaproj.github.io) installs Lean, which takes about 3 GB:

```sh
cd proofs
export AQUA_POLICY_CONFIG=$PWD/aqua-policy.yaml
aqua install
lake build --wfail
```

The build fails if a proof has a gap or a mistake, or if a theorem uses an unusual axiom. It also fails if [Goint.lean](Goint.lean) does not import a new file in `Goint`, directly or through another one.

This compares the two checkers. Without the variable, the test does nothing:

```sh
cd ..
GOINT_LEAN=$PWD/proofs/.lake/build/bin/checker go test -count=1 -run TestLean ./internal/temporal
```

To change a rule of the checker, begin with the document and its proof here. Then change the Go code. Until both are the same again, the comparison fails, even if only the order of what is left to show differs.
