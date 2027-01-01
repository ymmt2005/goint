# goint

goint checks specs in the language [Quint](https://quint.sh), and tests real code against them.

> This manual needs goint 0.4.0 or later. Older versions do not know the comments with `//goint:`.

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
- **It checks the checks.** With [mutants](mutants.md), goint shows that each rule in your spec can really fail.
- **It tests code.** goint chooses runs from a spec, and you repeat them in your real code, in [any language](testing-code.md). So a test has the situations that nobody thought of. [We measured](https://github.com/ymmt2005/goint/tree/main/oss) how many mistakes this finds in real systems.

## Where to start

| You | Start with |
|---|---|
| want to check a design, and have never written a spec | [Your first check](first-check.md) |
| want to test code | [Your first check](first-check.md), and then [Testing code against a spec](testing-code.md) |
| know Quint | [Moving from Quint](moving-from-quint.md) |
| have a message that you do not understand | [Troubleshooting](troubleshooting.md) |

You write the spec yourself, in the language Quint. goint does not make one from your code.
[Words](words.md) has the meaning of each special word in this manual.

## What it does not do

- **Symbolic checking**, such as for integers without a bound. `quint verify --backend=apalache` works on the same files.
- **Inductive invariants.** goint looks at all states that can be reached, and has no `--inductive-invariant`.
- **TLA+**, as input or output.

## Learning the language

This manual is about goint, and not about the language.
To learn that, see [Quint's own documentation](https://quint.sh/docs).
You can follow this manual without it, since the examples are small and explained.
