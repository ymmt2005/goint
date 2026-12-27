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
- **It checks the checks.** With [mutants](project.md#mutants), goint shows that each rule in your spec can really fail.
- **It tests code.** A spec can produce the test data for your real code, [in Go](go.md) or [in any other language](other-languages.md).

## What it replaces

| With Quint | With goint |
|---|---|
| `quint verify --backend=tlc`, which needs Java, Apalache and TLC | `goint verify` |
| `quint run`, `quint test`, `quint typecheck` | `goint run`, `goint test`, `goint typecheck` |
| A script that checks many models | `goint check` |
| Quint Connect, for tests in Rust | The Go package `mbt`, and `goint generate` for other languages |

If you use Quint already, start with [Moving from Quint](moving-from-quint.md).

## What it does not do

- **Symbolic checking and proofs.** `quint verify --backend=apalache` works on the same files.
- **Temporal properties**, such as "every request gets an answer at some time", and inductive invariants.
  [Temporal properties are planned](https://github.com/ymmt2005/goint/issues/1).
- **TLA+**, as input or output.

## Learning the language

This manual is about goint, and not about the language.
To learn that, see [Quint's own documentation](https://quint.sh/docs).
You can follow this manual without it, since the examples are small and explained.
