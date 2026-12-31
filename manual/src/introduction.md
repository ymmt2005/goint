# goint

goint checks specs in the language [Quint](https://quint.sh), and tests real code against them.

A spec describes a system by its states and the steps between them.
goint visits **every** state that the steps can lead to, in every order, and tells you when a rule of yours is broken.
So it finds the mistakes that tests miss, such as two people who buy the last ticket at the same moment.
[Your first check](first-check.md) shows exactly this, in about ten minutes.

## Why goint

- **One program.** goint is a single file, without Node.js, Java or downloads at run time.
  It works the same on Linux, macOS and Windows.
- **Fast.** A small model takes a few milliseconds, so you can check it whenever you save a file.
  The [benchmark](https://github.com/ymmt2005/goint#benchmark) has numbers.
- **It reads the same `.qnt` files as Quint.** The editor plugins and the other tools of Quint still work on your specs.
- **You can trust an `[ok]`.** goint compares states in full, checks each answer about a [temporal property](temporal.md#why-you-can-trust-the-answer) a second time, and is tested against Quint. [More about this](https://github.com/ymmt2005/goint#can-you-trust-an-ok).
- **It checks the checks.** With [mutants](project.md#mutants), goint shows that each rule in your spec can really fail.
- **It tests code.** goint chooses steps from a spec so that every two circumstances meet, or random ones if the model is too large to visit, and you run your real code through them, [in Go](go.md) or [in any other language](other-languages.md). [Working with histories](histories.md) explains it from the beginning. [Why these steps](data-files.md#why-these-steps) has the reasons, and figures from real systems.

## What it replaces

| With Quint | With goint |
|---|---|
| `quint verify --backend=tlc`, which needs Java, Apalache and TLC | `goint check` for the specs of a project, and `goint verify` for a single question |
| `quint run`, `quint test`, `quint typecheck` | `goint run`, `goint test`, `goint typecheck` |
| A script that checks many models | `goint check`, too |
| Quint Connect, for tests in Rust | The Go package `mbt`, and `goint generate` for other languages |

If you use Quint already, start with [Moving from Quint](moving-from-quint.md).

## What it does not do

- **Symbolic checking**, such as for integers without a bound. `quint verify --backend=apalache` works on the same files.
- **Inductive invariants.** goint looks at all states that can be reached, and has no `--inductive-invariant`.
- **TLA+**, as input or output.

## Learning the language

This manual is about goint, and not about the language.
To learn that, see [Quint's own documentation](https://quint.sh/docs).
You can follow this manual without it, since the examples are small and explained.
