# Memos: problems in Quint to report upstream

Found by comparing goint with Quint 0.35.0, and run again on **0.35.1** on 2026-12-26 with `quint repl --backend=typescript` and
`--backend=rust`.
The issues of `quint-co/quint`, open and closed, were searched for them on 2026-12-30. Search again before filing, since new ones come in often.
Some of the short ones have only a piece of a spec. They need a module that shows the problem before they can be filed.

They are sorted by what a bug does to somebody who trusts the answer of Quint, and then by how easily an ordinary spec meets it. The most severe come first. A memo is in the class of its worst effect:

- **A. Silently wrong, in ordinary specs.** The answer is wrong, and nothing says so. A broken spec can pass.
- **B. Silently wrong, in rarer specs.** The answer is wrong, and nothing says so. But it takes a special construct, one of the evaluators, or huge numbers.
- **C. A correct spec does not work.** Quint refuses it, crashes or does not end, or a correct test fails.
- **D. A mistake is found too late.** The checks accept a wrong spec. In most cases, it fails later with a message.
- **E. Minor.** Messages, flags and files.
- **F. Questions of intent.** Quint accepts what its manual forbids, or the manual does not say what is right.

The numbers do not change any more, since the tests and documents of goint refer to them. A new memo gets the next free number, and goes to its place in its class.
The column "Issue" has the link if somebody has reported the problem. "See" is before an issue that is related, but does not report the same problem. The line "Upstream" in a memo says what the
issue does not have yet. The problems of the issues without "see" were seen again on 0.35.1 with the example of the issue or a shorter one, except for #2070 and #1046, which were only read, and #1450, which was run only with `quint run`.

## Overview

| Class | Memo | Problem | Where | Issue |
|---|---|---|---|---|
| A | [1](#1-a-nested-call-of-an-operator-gives-a-wrong-value) | A nested call of an operator gives a wrong value | Both evaluators | [#1560](https://github.com/quint-co/quint/issues/1560), [#1042](https://github.com/quint-co/quint/issues/1042) |
| A | [2](#2-assume-is-ignored-in-an-instance) | `assume` is ignored in an instance | `quint verify`, both evaluators | [#1450](https://github.com/quint-co/quint/issues/1450) |
| A | [3](#3-an-action-that-does-not-set-a-variable-is-accepted) | An action that does not set a variable is accepted | Effect checker | |
| A | [4](#4-an-action-passes-as-an-invariant) | An action passes as an invariant | `quint run` | |
| A | [5](#5-a-value-inside-a-block-that-gives-an-operator-keeps-its-first-value) | A value inside a block that gives an operator keeps its first value | Both evaluators | |
| A | [6](#6-negative-numbers--and--depend-on-the-command) | Negative numbers: `/` and `%` depend on the command | `quint run` against `quint verify` | [#2070](https://github.com/quint-co/quint/issues/2070) |
| A | [7](#7-a-map-with-the-same-key-twice-has-three-values) | A `Map` with the same key twice has three values | All | |
| A | [8](#8-an-empty---invariant-checks-nothing) | An empty `--invariant` checks nothing | `quint verify --backend=tlc` | |
| A | [9](#9-a-local-value-that-is-first-used-in-a-later-state-has-the-value-of-that-state) | A local value that is first used in a later state has the value of that state | Both evaluators | |
| B | [10](#10-a-nondet-in-a-value-is-accepted-and-then-the-commands-disagree) | A `nondet` in a value is accepted, and then the commands disagree | `quint run` against `quint verify` | [#1046](https://github.com/quint-co/quint/issues/1046) |
| B | [11](#11-an-action-that-is-an-argument-runs-only-once-before-the-body) | An action that is an argument runs only once, before the body | `quint test`, `quint run`, both evaluators | |
| B | [12](#12-quint-test-in-rust-runs-a-local-action-only-once) | `quint test` in Rust runs a local action only once | `quint test`, Rust | |
| B | [13](#13-quint-run-merges-two-instances-of-a-module-inside-other-instances) | `quint run` merges two instances of a module inside other instances | Both evaluators | |
| B | [14](#14-quint-compile-confuses-an-imported-variable-with-a-private-one-of-an-instance) | `quint compile` confuses an imported variable with a private one of an instance | `quint compile`, `quint verify` | see [#1175](https://github.com/quint-co/quint/issues/1175) |
| B | [15](#15-a-second-instance-with--silently-replaces-the-first) | A second instance with `.*` silently replaces the first | `quint run`, `quint compile` | |
| B | [16](#16-typescript-a-call-into-another-instance-of-the-same-module-changes-the-constants) | TypeScript: a call into another instance of the same module changes the constants | TypeScript | see [#1560](https://github.com/quint-co/quint/issues/1560) |
| B | [17](#17-quint-test-a-way-of-any-that-fails-after-then-leaves-its-state-behind) | `quint test`: a way of `any` that fails after `then` leaves its state behind | Both evaluators | |
| B | [18](#18-nondet-never-chooses-some-elements-beside-a-map-without-keys) | `nondet` never chooses some elements beside a map without keys | Both evaluators | |
| B | [19](#19-rust-the-parts-of-a-random-map-of-maps-depend-on-each-other) | Rust: the parts of a random map of maps depend on each other | Rust | |
| B | [20](#20-tlc-takes-the-empty-set-for-apalachegenerate) | TLC takes the empty set for `apalache::generate` | `quint verify --backend=tlc` | |
| B | [21](#21-quint-run-crashes-or-says-ok-if-the-initial-action-is-not-possible) | `quint run` crashes or says `[ok]` if the initial action is not possible | `quint run`, both evaluators | [#1997](https://github.com/quint-co/quint/issues/1997) (closed) |
| B | [22](#22-a-constant-can-get-two-values) | A constant can get two values | Both evaluators | |
| B | [23](#23-isfinite-is-true-for-infinite-sets) | `isFinite` is true for infinite sets | Both evaluators | [#286](https://github.com/quint-co/quint/issues/286) |
| B | [24](#24-range-loses-precision-in-typescript) | `range` loses precision in TypeScript | TypeScript | |
| B | [68](#68-orkeep-and-fairness-with-a-set-of-variables-miss-steps) | `orKeep` and fairness with a set of variables miss steps | `quint verify --backend=tlc` | see [#630](https://github.com/quint-co/quint/issues/630), [#354](https://github.com/quint-co/quint/issues/354) |
| C | [25](#25-correct-actions-are-refused) | Correct actions are refused | Effect checker | [#1239](https://github.com/quint-co/quint/issues/1239) (one case) |
| C | [26](#26-a-built-in-operator-cannot-be-passed-by-its-name) | A built-in operator cannot be passed by its name | Both evaluators | [#1332](https://github.com/quint-co/quint/issues/1332) |
| C | [27](#27-a-constructor-gets-the-type-of-another-module) | A constructor gets the type of another module | Type checker | |
| C | [28](#28-an-exported-instance-loses-its-constants) | An exported instance loses its constants | `quint compile`, both evaluators | [#1148](https://github.com/quint-co/quint/issues/1148) |
| C | [29](#29-quint-verify-crashes-for-a-second-name-of-an-operator) | `quint verify` crashes for a second name of an operator | `quint verify` | |
| C | [30](#30-a-valid-and-is-taken-for-a-name) | A valid `and` is taken for a name | Parser | |
| C | [31](#31-quint-compile-doubles-the-variables-of-a-module-that-is-imported-by-two-ways) | `quint compile` doubles the variables of a module that is imported by two ways | `quint compile` | [#1364](https://github.com/quint-co/quint/issues/1364) |
| C | [32](#32-variables-with-the-same-name-in-two-modules-are-taken-for-one) | Variables with the same name in two modules are taken for one | Effect checker | [#1294](https://github.com/quint-co/quint/issues/1294) |
| C | [33](#33-two-instances-of-a-module-are-called-a-cycle) | Two instances of a module are called a cycle | Name resolution | |
| C | [34](#34-export-of-a-prefix-that-two-imports-have-exports-only-one) | `export` of a prefix that two imports have exports only one | Name resolution | see [#1097](https://github.com/quint-co/quint/issues/1097) |
| C | [35](#35-an-operator-inside-an-expression-has-only-one-type-if-it-has-an-annotation) | An operator inside an expression has only one type if it has an annotation | Type checker | see [#1013](https://github.com/quint-co/quint/issues/1013) |
| C | [36](#36-a-constant-with-a-type-of-its-own-module-does-not-fit-in-another-module) | A constant with a type of its own module does not fit in another module | Type checker | |
| C | [37](#37-a-type-with-parameters-loses-them-if-the-right-side-is-one-name) | A type with parameters loses them if the right side is one name | Parser | |
| C | [38](#38-quint-verify-fails-for-a-lambda-with-two-_) | `quint verify` fails for a lambda with two `_` | `quint compile`, `quint verify` | |
| C | [39](#39-rust-a-powerset-cannot-look-for-a-set-that-is-not-listed-yet) | Rust: a powerset cannot look for a set that is not listed yet | Rust | |
| C | [40](#40-nondet-with-a-set-of-tuples-of-tuples-fails) | `nondet` with a set of tuples of tuples fails | Both evaluators | |
| C | [41](#41-then-and-reps-count-as-reading-the-state) | `then` and `reps` count as reading the state | Effect checker | |
| C | [42](#42-typescript-lists-a-huge-set-to-look-for-it-in-a-small-one) | TypeScript lists a huge set to look for it in a small one | TypeScript | |
| C | [43](#43-quint-test-in-rust-crashes-for-a-test-without-a-boolean-value) | `quint test` in Rust crashes for a "test" without a Boolean value | `quint test`, Rust | [#1941](https://github.com/quint-co/quint/issues/1941) |
| C | [44](#44-deep-nesting-ends-with-maximum-call-stack-size-exceeded) | Deep nesting ends with `Maximum call stack size exceeded` | Effect checker | |
| D | [45](#45-oneof-without-a-nondet-is-accepted-after-another-nondet) | `oneOf` without a `nondet` is accepted after another `nondet` | Effect checker | |
| D | [46](#46-the-type-checker-forgets-the-annotation-of-a-generic-parameter) | The type checker forgets the annotation of a generic parameter | Type checker | |
| D | [47](#47-the-type-checker-takes-the-type-of-a-field-for-generic) | The type checker takes the type of a field for generic | Type checker | |
| D | [48](#48-the-type-checker-does-not-know-that-a-type-has-only-one-variant) | The type checker does not know that a type has only one variant | Type checker | see [#2022](https://github.com/quint-co/quint/issues/2022), [#2021](https://github.com/quint-co/quint/issues/2021) |
| D | [49](#49-the-last-assumption-is-not-checked-for-its-type) | The last assumption is not checked for its type | Type checker | |
| D | [50](#50-two-updates-of-a-variable-are-accepted-if-an-operator-ignores-them) | Two updates of a variable are accepted if an operator ignores them | Effect checker | |
| D | [51](#51-the-type-of-a-variable-stays-open-after-an-operator-sets-it) | The type of a variable stays open after an operator sets it | Type checker | see [#789](https://github.com/quint-co/quint/issues/789) |
| D | [52](#52-two-types-without-a-definition-are-one-type-if-they-have-the-same-name) | Two types without a definition are one type if they have the same name | Type checker | |
| D | [53](#53-a-record-type-can-have-a-field-twice-after-an-alias) | A record type can have a field twice after an alias | Type checker | |
| D | [54](#54-a-wrong-annotation-of-the-result-of-a-local-operator-is-accepted) | A wrong annotation of the result of a local operator is accepted | Type checker | |
| D | [55](#55-a-record-type-can-have-a-field-twice) | A record type can have a field twice | Type checker | |
| D | [56](#56-an-exported-instance-can-lose-its-constants-to-an-import-of-the-module-with-the-same-name) | An exported instance can lose its constants to an import of the module with the same name | Name resolution | see [#1097](https://github.com/quint-co/quint/issues/1097) |
| E | [57](#57-quint-verify---backendtlc---out-itf-writes-nothing) | `quint verify --backend=tlc --out-itf` writes nothing | `quint verify --backend=tlc` | |
| E | [58](#58---out-itf-with-several-traces-a-dot-in-a-directory-breaks-the-name) | `--out-itf` with several traces: a dot in a directory breaks the name | `quint run` | |
| E | [59](#59-quint-run---invariant-does-not-take-a-list) | `quint run --invariant` does not take a list | `quint run` | |
| E | [60](#60-quint-typecheck-crashes-after-some-syntax-errors) | `quint typecheck` crashes after some syntax errors | `quint typecheck` | |
| E | [61](#61-after-an-error-in-an-effect-no-later-definition-is-checked) | After an error in an effect, no later definition is checked | Effect checker | |
| E | [62](#62-the-place-of-multiple-updates-of-variable-is-the-variable) | The place of `Multiple updates of variable` is the variable | Effect checker | [#1253](https://github.com/quint-co/quint/issues/1253) |
| E | [63](#63-quint-compile-ends-with-an-internal-error-for-a-constant-without-a-value) | `quint compile` ends with an internal error for a constant without a value | `quint compile` | |
| F | [64](#64-a-run-can-be-part-of-a-condition) | A run can be part of a condition | Effect checker | |
| F | [65](#65-an-operator-can-give-an-operator-if-that-comes-from-a-parameter) | An operator can give an operator if that comes from a parameter | Effect checker | see [#1212](https://github.com/quint-co/quint/issues/1212) |
| F | [66](#66-tlc-accepts-alllists) | TLC accepts `allLists` | `quint verify --backend=tlc` | |
| F | [67](#67-the-two-evaluators-disagree) | The two evaluators disagree | Both evaluators | |
| F | [69](#69-enabled-and-temporal-definitions-are-accepted-in-actions) | `enabled` and temporal definitions are accepted in actions | Effect checker | see [#450](https://github.com/quint-co/quint/issues/450) |

Some have a cause in common, so one repair could solve both:

- [1](#1-a-nested-call-of-an-operator-gives-a-wrong-value) and [16](#16-typescript-a-call-into-another-instance-of-the-same-module-changes-the-constants): in TypeScript, all calls share the registers for parameters and constants.
- [5](#5-a-value-inside-a-block-that-gives-an-operator-keeps-its-first-value) and [9](#9-a-local-value-that-is-first-used-in-a-later-state-has-the-value-of-that-state): a local value is computed at its first use, and then kept too long.
- [11](#11-an-action-that-is-an-argument-runs-only-once-before-the-body) and [12](#12-quint-test-in-rust-runs-a-local-action-only-once): an action runs once, and then only gives its value.
- [18](#18-nondet-never-chooses-some-elements-beside-a-map-without-keys) and [40](#40-nondet-with-a-set-of-tuples-of-tuples-fails): `bounds` and `pick` do not count the parts of a tuple in the same way.
- [3](#3-an-action-that-does-not-set-a-variable-is-accepted) and [25](#25-correct-actions-are-refused): `unifyEntities` does not handle unions with variables.
- [10](#10-a-nondet-in-a-value-is-accepted-and-then-the-commands-disagree) and [45](#45-oneof-without-a-nondet-is-accepted-after-another-nondet): `NondetChecker` looks only at where a `nondet` is.
- [35](#35-an-operator-inside-an-expression-has-only-one-type-if-it-has-an-annotation) and [46](#46-the-type-checker-forgets-the-annotation-of-a-generic-parameter): `typeForName` returns an annotation as it is.
- [36](#36-a-constant-with-a-type-of-its-own-module-does-not-fit-in-another-module) and [52](#52-two-types-without-a-definition-are-one-type-if-they-have-the-same-name): names of types are compared as text.
- [53](#53-a-record-type-can-have-a-field-twice-after-an-alias) and [55](#55-a-record-type-can-have-a-field-twice): a record type can have a field twice. We do not know the cause.

[2](#2-assume-is-ignored-in-an-instance), [13](#13-quint-run-merges-two-instances-of-a-module-inside-other-instances), [14](#14-quint-compile-confuses-an-imported-variable-with-a-private-one-of-an-instance), [15](#15-a-second-instance-with--silently-replaces-the-first), [22](#22-a-constant-can-get-two-values), [28](#28-an-exported-instance-loses-its-constants), [31](#31-quint-compile-doubles-the-variables-of-a-module-that-is-imported-by-two-ways), [32](#32-variables-with-the-same-name-in-two-modules-are-taken-for-one), [33](#33-two-instances-of-a-module-are-called-a-cycle), [34](#34-export-of-a-prefix-that-two-imports-have-exports-only-one), [56](#56-an-exported-instance-can-lose-its-constants-to-an-import-of-the-module-with-the-same-name), [63](#63-quint-compile-ends-with-an-internal-error-for-a-constant-without-a-value) are all about instances, imports and exports, but have different causes.

## A. Silently wrong, in ordinary specs

The answer is wrong, and nothing says so. A broken spec can pass.

### 1. A nested call of an operator gives a wrong value

0.35.1, both evaluators. `quint run` and `quint verify --backend=tlc` contradict each other.

```quint
module nested {
  pure def twice(f: int => int, x: int): int = f(f(x))
  pure val nested = twice(x => twice(y => y + x, x), 1)

  var n: int
  action init = n' = 0
  action step = n' = n
  val isNine = nested == 9
  val isFour = nested == 4
}
```

The inner call is `g(x) = twice(y => y + x, x) = 3 * x`. So `nested` is `g(g(1))`, which is 9.

| | Result |
|---|---|
| `quint repl`, `nested`, TypeScript and Rust | `4` |
| `quint run --invariant=isNine --max-samples=1 --max-steps=1`, TypeScript and Rust | `[violation]` |
| `quint verify --backend=tlc --invariant=isNine` | `[ok]` |
| `quint verify --backend=tlc --invariant=isFour` | violated |

It is the same with a named operator: with `pure def g(x: int): int = twice(y => y + x, x)`, `twice(g, 1)` gives 4, while `g(g(1))` gives 9.

A definition inside an expression has the same problem. TLC gives 42 for this, and both evaluators give 61:

```quint
{ def f(x: int, h: int => int): int = h(x + 1) + x f(1, y => f(y * 10, z => z)) }
```

Cause in TypeScript: `runtime/impl/builder.js` keeps one register for each parameter ("Every parameter has a single register, and
we just change this register's value before evaluating the body"). The inner call of `twice` overwrites `f` and `x` of the outer call, which
still needs `f` for its second application. I did not read the Rust source. The same result suggests the same cause.
Possible fix: save the registers before a call, and restore them afterwards.

Upstream: [#1560](https://github.com/quint-co/quint/issues/1560) is the same problem, with a fold in the operator, and names the same cause. [#1042](https://github.com/quint-co/quint/issues/1042) is an older report of it. New here: an example without a fold, the definition inside an expression, the evaluator in Rust, and that TLC gives another answer.

### 2. `assume` is ignored in an instance

0.35.1. The usual place of an `assume` is a module with constants, but `quint compile` drops it when another module makes an instance:

```quint
module Ring {
  const N: int
  const K: int
  assume enough = N <= K
  var x: int
  action start = x' = N
  action keep = x' = x
}
module main {
  import Ring(N = 5, K = 2).*
  action init = start
  action step = keep
  val inv = x == 5
}
```

`quint verify --backend=tlc --main=main --invariant=inv` says `[ok]`. In the main module, a false `assume` is an error of TLC.
`quint run` and `quint test` ignore every `assume`. goint checks those of all modules and instances that the program uses.

Upstream: [#1450](https://github.com/quint-co/quint/issues/1450) reports it for Apalache. New here: TLC. [#1182](https://github.com/quint-co/quint/issues/1182) and [#235](https://github.com/quint-co/quint/issues/235) ask for `assume` in the simulator.

### 3. An action that does not set a variable is accepted

0.35.1. A wrong spec passes:

```quint
module m {
  var x: int
  var y: int
  action f(a) = any { a, all { a, y' = 1 } }
  action init = all { x' = 0, y' = 0 }
  action step = f(x' = 1)
  val small = x < 5
}
```

One branch does not set `y`. `quint typecheck` finds nothing. With an invariant that reads `y`, `quint run` ends with `[QNT502]: Variable y not
set`. With `small`, nothing tells. Written without `f`, as `any { x' = 1, all { x' = 1, y' = 1 } }`, it is refused: `Expected [x] and [x,y] to be the same`.

Cause: `unifyEntities` in `effects/base.ts` binds a variable to whatever is on the other side. Here this is the union of `a` and `y`, which contains
the variable itself. `bindEntity` makes two bindings of it, `a := a` and `a := y`, and the first one hides the second. With two variables on each side, it
is an error as it should be. Possible fix: if the variable is in the union, the rest of the union has to be empty.

### 4. An action passes as an invariant

0.35.1. With this, `quint run --invariant=wrong` says `[ok] No violation found`:

```quint
module m {
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  action wrong = n' = 5
}
```

It is the same with `--invariant="n' = 5"`, which is easy to write in place of `n == 5`. An assignment is always true. For `--init` and `--step`, `toExpr` in
`cliHelpers.ts` looks at what a name stands for, but not for an invariant.

### 5. A value inside a block that gives an operator keeps its first value

0.35.1, both evaluators.

```quint
module old {
  var n: int
  action init = n' = 1
  action step = n' = n + 1
  def plus = { val z = n (k) => k + z }
  invariant same = plus(5) == 5 + n
  run aTest = init.expect(plus(5) == 6).then(step).expect(plus(5) == 7)
}
```

`plus(5)` is 6 in every state. So `quint run --invariant=same` finds a violation that is not there, and `aTest` fails. It can also hide a violation. In TypeScript, the value
is even kept for the next test of the same `quint test`, so a correct test can fail because of the one before it.

In `builder.ts`, the `let` clears the cache of `z` when its block ends. But the operator runs only after that. It fills the cache again, and nothing clears it any more: only
definitions of the module are in `cachesToClear`. Without a `val` there is no cache, so `(k) => k + n` is right. goint takes the value in the state (`laterValueTest`).

It is the same for a block that is an argument or a local definition, and then it can go wrong within one state, without any variable:

```quint
module sizes {
  var n: int
  action init = n' = 1
  action step = n' = n
  pure def total(sets) = sets.map(s => s.map({ val k = s.size() (b) => k }))
  invariant inv = total(Set(Set(1), Set(1, 2))) == Set(Set(1), Set(2))
}
```

`inv` holds, but `quint run --invariant=inv` says `[violation]`: `k` keeps the size of the set that comes first. `goint verify` says `[ok]` (`laterElementTest`).

### 6. Negative numbers: `/` and `%` depend on the command

0.35.1. `quint run` and `quint verify` contradict each other in ordinary specs.

| | `quint run`, `quint repl` | `--backend=tlc` | `--backend=apalache` |
|---|---|---|---|
| `-7 / 2` | -3 | -4 | -3 as it stands here, and -4 for `n / t` with `n = -7`, `t = 2` |
| `-7 % 2` | -1 | 1 | -1 as it stands here, and 1 for `n % t` |
| `7 / -2` | -3 | -4 | -3 |
| `7 % -2` | 1 | An error of TLC: the second argument should be positive | 1 |

So Apalache even contradicts itself: it probably computes with literals in another way than with variables.

```quint
module ring {
  var at: int
  action init = at' = 2
  action step = at' = (at - 1) % 5
  invariant inRing = at.in(0.to(4))
}
```

`quint run` finds a violation in this module, and `quint verify` says `[ok]`. The documentation only says that `i == (i / j) * j + i % j`, which holds for all of them.
goint does what TLC does.

Upstream: [#2070](https://github.com/quint-co/quint/issues/2070) asks what the right result is. New here: Apalache gives another result for variables than for literals, and the example with the ring, where `quint run` and `quint verify` disagree about an invariant.

### 7. A `Map` with the same key twice has three values

0.35.1. No command says that something is wrong.

| | `quint run`, `quint repl` | `--backend=tlc` | `--backend=apalache` |
|---|---|---|---|
| `Map(1 -> 5, 1 -> 3).get(1)` | 3, the last one | 3, the first one in the order of TLC. For strings, that is the one which appears first in the program | 5, the first one |
| `Map(1 -> 3, 1 -> 5).get(1)` | 5 | 3 | 3 |

This is easy to write by accident, as in `Map(payer -> -1, payee -> 1)` where both are the same. `setToMap` with several values for a key has the same
problem, and there even the two evaluators differ. It should be an error.

### 8. An empty `--invariant` checks nothing

0.35.1, `quint verify --backend=tlc`.

```quint
module counter {
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
  invariant small = n < 3
}
```

`--invariant=` says `[ok] No violation found`, although `small` is false after 3 steps, and is checked without the flag. This happens in a
script with `--invariant="$INV"` where the variable is not set. The empty text becomes `and()`, which is true. It should be an error, since
there is `--no-invariant`. `--invariants "$INVS"` does the same. Without the quotes, Quint gets no value at all, and checks the declared
invariants.

### 9. A local value that is first used in a later state has the value of that state

0.35.1, both evaluators.

```quint
module before {
  var n: int
  action init = n' = 0
  action inc = n' = n + 1
  run laterTest = init.then({ val old = n inc.then(all { assert(old == 0), inc }) })
  run sameTest = init.then({ val old = n all { assert(old == 0), inc }.then(all { assert(old == 0), inc }) })
}
```

`laterTest` fails and `sameTest` passes. The only difference is that `sameTest` also uses `old` before the step. A local value is computed when something uses it, and then kept. So
`val old = n` followed by a step compares `n` with itself if nothing has used `old` before, and a check such as "this step does not change n" always passes. Either the value
of its place, as in goint, or an error would be clear (`placeValueTest`).

## B. Silently wrong, in rarer specs

The answer is wrong, and nothing says so. But it takes a special construct, one of the evaluators, or huge numbers.

### 10. A `nondet` in a value is accepted, and then the commands disagree

0.35.1.

```quint
module lossy {
  var n: int
  action init = n' = 0
  action step = n' = 1 - n
  pure def lost = { nondet x = 1.to(200).oneOf() x <= 100 }
  invariant always_lost = lost
  invariant same = lost == lost
}
```

`quint typecheck` accepts this. For both invariants, `quint verify` says `[ok]`, and `quint run` says `[violation]`, with both evaluators. TLC takes `lost` for "there is an
`x` with ...", and the simulator draws a number at each use. So a `pure def` is not even equal to itself.

By `docs/content/docs/lang.md`, this is no correct spec:

- The table of modes for `nondet x = e1; e2` says that `e2` is an Action, and that the whole is an Action.
- "applying an expression of the Action mode in another mode is not allowed", and the expression of a `pure def` is Stateless.
- The condition of `expect` "must be a non-action Boolean expression".

`NondetChecker.ts` checks only that a `nondet` is not at the top level ("'nondet' can only be used inside actions") and that a Boolean follows it. The effect of a `nondet`
has no part for the choice, so the check of the qualifiers does not see it either. One of Quint's own fixtures has a `nondet` in the condition of `expect`
(`evaluator/fixtures/jmt/test/proofs_test.qnt`), so a fix would need a change there, or another rule in the manual.

Upstream: [#1046](https://github.com/quint-co/quint/issues/1046) is the same problem. A comment of 2026-12-27 already has an example where `quint run` and `quint verify --backend=tlc` disagree. New here: `lost == lost`, and what the manual says. [#381](https://github.com/quint-co/quint/issues/381) is about effects for `oneOf`, which would find this.

### 11. An action that is an argument runs only once, before the body

0.35.1, both evaluators. The call evaluates the argument once, and the body only sees its value `true`. So a wrong test can pass:

```quint
module coin {
  var n: int
  action init = n' = 0
  action fair = { nondet k = 1.to(200).oneOf() k > 100 }
  action both(a) = any { all { a, init }, all { a.fail(), init } }
  run calledTest = init.then(both(fair))
  run writtenTest = init.then(any { all { fair, init }, all { fair.fail(), init } })
}
```

The two tests mean the same. With `quint test --max-samples=1000`, `writtenTest` fails after a few samples, as it should, and `calledTest` passes all of them: `a` has the same value in both places, so one of
the two ways is always possible. `quint verify` puts the action in place of the parameter, so a specification can mean two things.

A correct test can fail for the same reason:

```quint
module m {
  var n: int
  action init = n' = 0
  action inc = n' = n + 1
  action twice(a) = a.then(a)
  run directTest = init.then(inc.then(inc)).expect(n == 2)
  run passedTest = init.then(twice(inc)).expect(n == 2)
}
```

`directTest` passes. `passedTest` fails with `[QNT502] Variable n not set`: the second `a` only gives `true`, so the
second state of the `then` has no variables.

The same happens with a variable that the operator assigns to. With `action change(v, e) = v' = e`, `run aTest = init.then(change(n, 5)).expect(n == 5)` stops with "Variable n
not set" in both evaluators. Without the `expect`, the test passes, although `n` never gets a value: the trace has a variable `v` instead. `quint run` with the step
`change(n, 5)` stops with the same mistake, but only when the second step reads `n`. The effect checker accepts it, and `quint verify --backend=tlc` runs it.

### 12. `quint test` in Rust runs a local action only once

0.35.1. The first use runs the action, and each later one only gives the same value. So a wrong test can pass:

```quint
module coin {
  var n: int
  action init = n' = 0
  action fair = { nondet k = 1.to(200).oneOf() k > 100 }
  run localTest = init.then({ action c = fair any { all { c, init }, all { c.fail(), init } } })
}
```

If both uses of `c` make their own choice, `any` sometimes has no way that is possible. With `quint test --max-samples=1000`, TypeScript finds this after a few samples. With Rust, all of them pass, since `c` has the same
value in both places.

A correct test can fail for the same reason. TypeScript passes this one, and Rust fails with `[QNT502] Variable n not set`:

```quint
module m {
  var n: int
  action init = n' = 0
  action inc = n' = n + 1
  run localActionTest = { action go = inc init.then(go).then(go) }.expect(n == 2)
}
```

### 13. `quint run` merges two instances of a module inside other instances

0.35.1, both evaluators. `quint verify --backend=tlc` is right, so the two contradict each other.

```quint
module Inner {
  const N: int
  var x: int
  action start = x' = N
  action keep = x' = x
}
module Middle {
  const K: int
  import Inner(N = K) as i
  action begin = i::start
  action stay = i::keep
  val value = i::x
}
module nested {
  import Middle(K = 1) as a
  import Middle(K = 2) as b
  action init = all { a::begin, b::begin }
  action step = all { a::stay, b::stay }
  val differ = a::value != b::value
}
```

There are two variables, 1 and 2. `quint run --main=nested --invariant=differ` has only one, `Middle::i::x: 1`, and reports a violation.
`quint verify --backend=tlc` says `[ok]`. The evaluators name a variable after the instance `i` in `Middle`, without the instances
around it, and also keep one value of `N` for both.

### 14. `quint compile` confuses an imported variable with a private one of an instance

0.35.1. `quint verify` uses the same program. `quint run` is right.

```quint
module Counter {
  var x: int
  action reset = x' = 0
  action startAt(n) = x' = n
  action keep = x' = x
}
module Proto {
  const N: int
  import Counter.*
  action begin = startAt(N)
  action stay = keep
  val value = x
}
module leak {
  import Counter.*
  import Proto(N = 5).*
  action init = all { reset, begin }
  action step = all { keep, stay }
  val apart = x == 0 and value == 5
}
```

`Proto` does not export `x`, so `x` in `leak` is that of `Counter`. The compiled program has
`apart = and(eq(leak::Proto::x, 0), eq(leak::Proto::value, 5))`, while `reset` sets `x`. So `quint verify --backend=tlc --invariant=apart`
reports a violation, and `quint run` does not. With `import Proto(N = 5) as p` both are right.

Cause: `flattenModules` resolves names again with modules that are flat already. There, what a module imports looks like its own
definitions, so `copyNames` does not hide it.

Upstream: [#1175](https://github.com/quint-co/quint/issues/1175) is another case where names are mixed up when modules are made flat: after `import A.b`, the `a` in the definition of `b` becomes the `a` of the importing module. `quint compile` still does this, and the evaluators do not.

### 15. A second instance with `.*` silently replaces the first

0.35.1. `import M(N = 1).*` beside `import M(N = 2).*`: `quint run` silently takes the last one, and `quint compile` ends with an internal error,
`[QNT102] Module with name 'main::M' was already defined`.

### 16. TypeScript: a call into another instance of the same module changes the constants

0.35.1, only the TypeScript evaluator (`--backend=typescript`).

```quint
module lib {
  const N: int
  def add(f, k) = f(k) + N
}
module two {
  import lib(N = 1) as A
  import lib(N = 10) as B
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  invariant right = B::add(k => A::add(j => j, k), 100) == 111
}
```

`right` holds, but `quint run --main=two --invariant=right --backend=typescript` says `[violation]`: `N` is 1 for the rest of `B::add` after the call of `A::add`, so the sum is 102.
The evaluator in Rust and `goint` say `[ok]` (`innerInstanceTest`).

Cause: `buildUnderDefContext` in `builder.ts` writes the constants of an instance to registers before each call. All instances share these registers, and nothing sets them
back after the call.

Upstream: [#1560](https://github.com/quint-co/quint/issues/1560) has a similar cause, but is about the registers of parameters, and not of constants. A repair of one does not have to repair the other.

### 17. `quint test`: a way of `any` that fails after `then` leaves its state behind

0.35.1, both evaluators.

```quint
module leftover {
  var x: int
  action init = x' = 0
  action inc = x' = x + 1
  run aTest = init.then(any { inc.then(all { x > 5, inc }), x' = x + 10 }).expect(x == 10)
}
```

The first way of `any` is never possible, so `x` should be 10. The test passes with some seeds, and fails with others: if `any` tries the first way first, `then` moves the
state on to `x == 1`, and nothing takes this back when the rest fails. The second way then starts there, and gives 11. `actionAny` restores the next state, but not the
current one. goint goes back to the state before `any` (`anyLeavesTest`).

### 18. `nondet` never chooses some elements beside a map without keys

0.35.1. Both evaluators, without a message. `quint run --invariant=small` finds no violation here, and `n` can be 20:

```quint
module m {
  var n: int
  action init = { nondet p = tuples(Set().setOfMaps(1.to(5)), 1.to(20)).oneOf() n' = p._2 }
  action step = n' = n
  val small = n <= 5
}
```

Cause: `bounds` has one number for each part of the tuple. `pick` needs none for a map without keys, so the next part gets its number, which is always 0. So the next part is always its first element. Memo [40](#40-nondet-with-a-set-of-tuples-of-tuples-fails) has the same cause.

### 19. Rust: the parts of a random map of maps depend on each other

0.35.1.

```quint
module m {
  var t: str -> (str -> str)
  pure val C = Set("A", "B")
  pure val N = Set("x", "y", "z")
  action init = { nondet a = C.setOfMaps(C.setOfMaps(N)).oneOf() t' = a }
  action step = t' = t
  observation same = t.get("A") == t.get("B")
}
```

`t` has 81 possible values, and in 9 of them `same` is true: 11%. `quint run --max-samples=2000 --max-steps=0` observes it in 34% of the traces with Rust, and in 10%
with TypeScript. So some values come rarely or never. The example `cosmos/ics20/denomTrace.qnt` shows it: `quint test --main=randomChannelsTests` has to fail, as its
comment says. It does so with TypeScript after a few samples, and passes 10000 samples with Rust.

### 20. TLC takes the empty set for `apalache::generate`

0.35.1, wrong result.

```quint
module g {
  var s: Set[int]
  action init = { nondet x: Set[int] = apalache::generate(3) s' = x }
  action step = s' = s
  invariant empty = s == Set()
}
```

`quint verify --invariant=empty` finds a violation with `Set(0)`. With `--backend=tlc`, it says `[ok] No violation found`, since the operator is `Gen(__size) == {}` in the
`Apalache.tla` that TLC reads. A refusal would be better.

### 21. `quint run` crashes or says `[ok]` if the initial action is not possible

0.35.1.

```quint
module m {
  var n: int
  action init = all { false, n' = 0 }
  action step = n' = n + 1
  invariant ok = n >= 0
}
```

With Rust, `quint run m.qnt` prints `[violation] Found an issue`, and then the program ends with `TypeError: Cannot read properties of undefined (reading
'length')` in `cliCommands.js`: there is no trace to show. The simulation also stops at the first sample whose initial action is not possible because of a
random choice. With TypeScript, `quint run` says `[ok] No violation found`, though there is no state.

Upstream: [#1997](https://github.com/quint-co/quint/issues/1997) reports the crash with Rust. Its author closed it after a few minutes as "not planned", without a comment, but it still happens. [#2154](https://github.com/quint-co/quint/issues/2154), which is open, says that the crash needs a repair. New here: TypeScript says `[ok]` though there is no state.

### 22. A constant can get two values

0.35.1. `import lib(N = 1, N = 2) as L` is accepted. `L::N` is 2 in TypeScript, and 1 in Rust.

### 23. `isFinite` is true for infinite sets

0.35.1. Both evaluators, against the documentation of `isFinite` in `builtin.qnt`, which has the example `assert(!Nat.isFinite())`.

| Expression | TypeScript and Rust |
|---|---|
| `Int.isFinite()`, `Nat.isFinite()` | `true` |
| `Int.powerset().isFinite()` | `true` |
| `Set(1).setOfMaps(Int).isFinite()` | `true` |

It is the same with `tuples(Int, Set(1)).isFinite()`, for which TLC says `false`. goint gives `false` for `Int` and `Nat`, and the same as the
evaluators for `setOfMaps` and `tuples`.

Upstream: [#286](https://github.com/quint-co/quint/issues/286) is open, but has no example. A comment there asks what is to be repaired, and the table above answers that.

### 24. `range` loses precision in TypeScript

0.35.1. Above 2^53, both the values and the length are wrong.

```quint
range(9007199254740993, 9007199254740996)
```

- TypeScript: `[9007199254740992, 9007199254740992, 9007199254740992, 9007199254740992]`, 4 elements.
- Rust: `[9007199254740993, 9007199254740994, 9007199254740995]`, which is right.

Above 2^63, TypeScript gives an empty list: `range(9223372036854775806, 9223372036854775809)` is `[]`. Rust gives the 3 elements.

Cause: `case 'range'` in `runtime/impl/builtins.js` converts both limits with `Number(...)`.

### 68. `orKeep` and fairness with a set of variables miss steps

0.35.1, wrong result.

```quint
module swap {
  var x: int
  var y: int
  action init = all { x' = 1, y' = 2 }
  action step = all { x' = y, y' = x }
  temporal kept = always((x > 5).orKeep(Set(x, y)))
  temporal keptTuple = always((x > 5).orKeep((x, y)))
  temporal swaps = weakFair(step, Set(x, y)) implies eventually(x == 2)
  temporal swapsTuple = weakFair(step, (x, y)) implies eventually(x == 2)
}
```

Each step changes both variables, and x is never above 5. But `quint verify --backend=tlc --temporal=kept` says `[ok]`. With `keptTuple`, it finds the violation. In the same way, `swaps` is
violated and `swapsTuple` holds. `Set(x, y)` stays the same value if x and y exchange theirs, so TLC takes the step for one that changes nothing.

The manual says that the last argument is "a variable or a tuple of variables". The checks should refuse a set. The examples of Quint use one, as in `step.weakFair(Set(system))`. That is right only since it has a single variable.

Upstream: [#630](https://github.com/quint-co/quint/issues/630) and [#354](https://github.com/quint-co/quint/issues/354) ask for other arguments of `orKeep`, or for none. They do not say that a set gives wrong answers. Nor do they mention fairness.

## C. A correct spec does not work

Quint refuses it, crashes or does not end, or a correct test fails.

### 25. Correct actions are refused

0.35.1. All of these are accepted if one writes the calls out.

```quint
action pick(a, b, c, d) = any { all { a, b }, all { c, d } }
```

`Unification for unions of entities is not implemented`, already at the definition. Other cases of the same kind:

- `action g(c, a, b) = if (c) all { a, b } else all { x' = x, y' = y }` with the call `g(x > 0, x' = 1, y' = 1)`: `Expected [x,y] and [x] to be
  the same`, and also `Multiple updates of variable x`, which there are not.
- An operator that is a parameter has one effect for all its calls in the definition: `action f(g, a, b) = any { all { g(a), b }, all { g(b), a } }`
  with the call `f(p => p, x' = 1, y' = 1)`.
- `def f(a) = { action k = any { x' = 2, a } a }` says that `f` updates `x`, because of `k`, which nothing uses.
- With `pure def ini(q: int, f: Option[(int) => Set[int]]): Set[int] = match f { | Some(g) => g(q) | None => Set() }`, the call `ini(1, None)` gives
  `Can't unify different types of effects`.

A comment in `unifyEntities` says that this should never be needed. Possible fix: keep equations between unions with variables as a part of the effect of the definition, and
check them at each call, where the variables are known. goint does this.

Upstream: [#1239](https://github.com/quint-co/quint/issues/1239) is a case of the operator that is a parameter: `maxBy(set, f, initial)` calls `f` for the elements and for `initial`, so both must read the same variables. The other cases are new.

### 26. A built-in operator cannot be passed by its name

0.35.1. Both evaluators, although the type checker accepts it.

```quint
[1, 2, 3].foldl(0, iadd)                  // want 6
Set(Set(1), Set(2)).map(getOnlyElement)   // want Set(1, 2)
```

- TypeScript: `[QNT404]: Unknown builtin iadd`.
- Rust: `Fatal error from Rust evaluator: not implemented: Unknown builtin name: iadd`, then `[QNT000]`.
  This also ends the whole REPL session.

The notes of 0.35.1 say that `quint verify` now handles exactly this case, `S.map(getOnlyElement)`. So it seems to be meant to work.

Upstream: [#1332](https://github.com/quint-co/quint/issues/1332) is the same problem, in an older evaluator. New here: the evaluator in Rust, where it ends the REPL.

### 27. A constructor gets the type of another module

0.35.1. It refuses this right spec:

```quint
module lib {
  type Same[a] = Ok(a) | Err(a)
}
module main {
  import lib as L
  type Result[a, e] = Ok(a) | Err(e)
  pure def div(a: int, b: int): Result[int, str] = if (b == 0) Err("zero") else Ok(a / b)
}
```

`Couldn't unify str and int`. Without `Same`, it is accepted. With `type R = Ok(int) | Err(str)` in `lib`, the annotation of `Ok` in `main` is
"too general".

Cause: the parser makes a definition of each constructor, such as `Ok(x: a): Result[a, e] = variant("Ok", x)`. For `variant`, the constraint
`isDefined` in `types/constraintSolver.ts` takes the first type definition that unifies, and keeps the values from that. `Same` does, with `a` and `e`
as one variable. Possible fix: nothing is left to find if the type of the variant is the one of the annotation.

### 28. An exported instance loses its constants

0.35.1, `quint compile` and both evaluators.

```quint
module M { const N: int
  var x: int
  action start = x' = N }
module A { import M(N = 7) as m
  export m }
module main { import A.*
  action init = m::start
  action step = m::start }
```

`[QNT500]: Uninitialized const N`. It is the same with `import M(N = 7).*` and `export M.*`. `enterInstance` in `collector.ts` keeps the
table of names under the prefix, but `enterExport` then marks the names as coming from the export, and not from an instance.

It is also the same if `A` has another import of `M`, such as `import M as p` or `import M(N = 1) as p`.

Upstream: [#1148](https://github.com/quint-co/quint/issues/1148) is the same problem: its first example ends with the same error if one runs `cInit2` and `cStep2`. New here: `export m` with the prefix, and the cause.

### 29. `quint verify` crashes for a second name of an operator

0.35.1.

```quint
module names {
  var n: int
  action first(a) = all { n < 3, a }
  action other = first
  action init = n' = 0
  action step = other(n' = n + 1)
  invariant small = n < 3
}
```

`quint typecheck` accepts it, and `quint run` finds the violation with both evaluators. `quint verify` says "internal error: while type checking in Apalache". The same happens for a
local second name, with "while parsing in Apalache". A second name of a generic operator inside a definition fails in the same way, also if the operator is no action:
`val a = { def f(x) = 1 { def g = f g(true) } }`.

### 30. A valid `and` is taken for a name

0.35.1. After a definition without a semicolon, this is refused:

```quint
val inv = {
  val top = limit
  (n > top) and -n < 5
}
```

`[QNT008]: Reserved keyword 'and' cannot be used as an identifier.` It works with a semicolon after `limit`, or with `(-n < 5)`. It is the
same with `or`, `iff`, `implies` and `leadsTo`, if a `-` or a `[` follows.

Cause: the grammar accepts reserved words as identifiers, to give a better error (`identifier : ... | reserved {...}`). So
`limit(n > top)` as the definition and `and - n < 5` as the body is a reading that works, and it comes first.

The body of a definition is optional in the grammar, with a similar effect: `{ def g(x: b): Box[b] = Set(x) [1] }` gives `[QNT006]: unexpected
'=', did you mean '=='?`. Quint takes `def g(x: b): Box` for the definition, and `[b] = Set(x)[1]` for the expression after it. With `Set[b]` as the
type, it is accepted.

### 31. `quint compile` doubles the variables of a module that is imported by two ways

0.35.1. A module that is imported by two ways, once with a prefix, has its variables twice in `quint compile`: `t::x` and `x` for
`import P as t` beside `import B.*`, where `B` has `import P.*`. The checker for effects and `quint run` have one `x`. `quint verify --backend=tlc` stops, since
one of the two never gets a value.

Upstream: [#1364](https://github.com/quint-co/quint/issues/1364) is the same problem. It has no example in its text, so the one above is new.

### 32. Variables with the same name in two modules are taken for one

0.35.1. If two modules `P1` and `P2` each have a `var x`, the two are taken for one variable: `[QNT202]: Multiple updates of variable x`. It is the same if both are imported with a
prefix, if only one of them is, and if other modules import them.

Upstream: [#1294](https://github.com/quint-co/quint/issues/1294) is the same problem, for modules that are imported directly.

### 33. Two instances of a module are called a cycle

0.35.1. `import M(N = 1) as a` and `import M(N = a::n) as b` is called a cycle (`QNT099`), although `a` does not need `b`. `graphAddImports` adds
all imports of `M`, and not only the one that the name comes from.

### 34. `export` of a prefix that two imports have exports only one

0.35.1. With `import a as p`, `import c as p` and `export p`, only the names of `c` are exported.

Upstream: [#1097](https://github.com/quint-co/quint/issues/1097) has the same cause: `enterImport` in `collector.ts` keeps the names of a prefix in the table of the modules (`definitionsByModule`), so a prefix replaces a module or another prefix with the same name.

### 35. An operator inside an expression has only one type if it has an annotation

0.35.1. `{ pure def id(x: a): a = x (id(1), id("s")) }` is an error, and it is none without the annotation. `typeForName` returns the annotation without new variables. A comment in `collector.ts` (`#1013`) says that
something breaks if a definition of a module keeps its annotation, which could be the same.

Upstream: [#1013](https://github.com/quint-co/quint/issues/1013) is the issue that the comment means.

### 36. A constant with a type of its own module does not fit in another module

0.35.1. With `type T` and `const c: T` in a module `M`, and `import M as N` in another one, `N::c == d` is an error for `const d: N::T`: `Couldn't
unify uninterpreted type T with different type`. The names are compared as text.

### 37. A type with parameters loses them if the right side is one name

0.35.1.

```quint
type Id = int
type Tagged[t] = Id
val tag: Tagged[str] = 1    // too many arguments supplied: Tagged only accepts 0 parameters
```

Cause: `exitTypeSumDef` in `ToIrListener.ts` makes the alias for `type T = A` without `params`. goint keeps the parameters.

### 38. `quint verify` fails for a lambda with two `_`

0.35.1. `Set(1).fold(0, (_, _) => 1)` is accepted by `quint typecheck`, `quint run` and `quint test`. `quint verify` and `quint compile --target=tlaplus` say:
`Internal error while flattening [QNT101] Conflicting definitions found for name '__16' in module 'main'`.

### 39. Rust: a powerset cannot look for a set that is not listed yet

0.35.1. `Set(1).powerset().contains(1.to(2))` is `false` in TypeScript. In Rust, it ends the run: `[QNT500] contains not implemented for PowerSet(Set({Int(1)}))`. The same
happens with every argument that Rust keeps as a description, such as `[1].indices()`, `tuples(...)`, `S.setOfMaps(T)` or another powerset. A set that is written out, or a
union, is fine.

### 40. `nondet` with a set of tuples of tuples fails

0.35.1.

```quint
run nestTest = { nondet x = tuples(tuples(1.to(2), 1.to(2)), 1.to(2)).oneOf() n' = x._2 }
```

TypeScript says `[QNT501] Internal error: too few positions. Report a bug.` Rust crashes. `bounds` has one number for each part of the outer tuple, and `pick`
needs one for each part of the inner ones.

### 41. `then` and `reps` count as reading the state

0.35.1. Each `then` and `reps` counts as reading the state, so `pure def f(q) = true.then(true)` is an error. `expect` forgets what its second argument
reads. Their signatures in `builtinSignatures.ts` have the variable `r` for this in the result only, or not at all.

### 42. TypeScript lists a huge set to look for it in a small one

0.35.1.

```quint
1.to(1073741824).in(Set(Set(1), Set(1, 2)))
```

- TypeScript: no answer after 30 seconds.
- Rust: `false` after a few seconds at most.

With `Set(1, 2).powerset()` on the right side, TypeScript gives `false` at once too. The sizes differ, so there is no need to list the
elements.

### 43. `quint test` in Rust crashes for a "test" without a Boolean value

0.35.1. For `pure def defTest = 3`, or a definition with parameters whose name ends with `Test`, the Rust evaluator panics with `Expected boolean`, and `quint
test` reports a failed test. TypeScript ignores such definitions.

Upstream: [#1941](https://github.com/quint-co/quint/issues/1941) is the same problem. New here: definitions with parameters.

### 44. Deep nesting ends with `Maximum call stack size exceeded`

0.35.1. The effect checker ends with this error of JavaScript for a deeply nested expression.

## D. A mistake is found too late

The checks accept a wrong spec. In most cases, it fails later with a message.

### 45. `oneOf` without a `nondet` is accepted after another `nondet`

0.35.1. `[QNT203]` is there to refuse this, but it does not:

```quint
action step = { nondet i = Set(1).oneOf()
  x' = Set(2, 3).oneOf() }
```

The Rust evaluator picks a value. The TypeScript one ends with `[QNT000]: Unknown stateful op`. Without the line with `nondet`, both refuse it.

Cause: `NondetChecker` keeps the qualifier of the last definition that it entered, and does not go back at its end. Possible fix: restore it in `exitOpDef`.

### 46. The type checker forgets the annotation of a generic parameter

0.35.1. It accepts this, and `quint run` then fails with `[QNT500] Expected integer`:

```quint
module m {
  def f(v: a): int = {
    val x = Set(v).filter(z => true)
    val y = v + 1
    y
  }
  var n: int
  action init = n' = f("s")
  action step = n' = n
}
```

Without `x`, there is the right error: `Type annotation is too general: a should be int`.

Cause, in `types/constraintGenerator.ts`: `typeForName` returns `def.typeAnnotation` for a parameter, which is always `a`. When the
constraints of `x` are solved, `a` gets another variable as its value, and everything in scope then has that one. So `v` in `y` has the type
`a`, which nothing else knows any more, and `a := int` has no effect. Possible fix: return the type from `fetchResult`, as for a `var`. The
constraint in `enterLambda` already has the annotation.

### 47. The type checker takes the type of a field for generic

0.35.1. It accepts this, and `quint run` then fails with `[QNT500] Expected integer`:

```quint
module m {
  pure def f(r) = {
    val n = r.a
    val m = r.b
    n * m
  }
  var n: int
  action init = n' = f({ a: 1, b: "s" })
  action step = n' = n
}
```

The type of `f` is `{ a: int, b: t } => int` for any `t`. With `r.a * r.b`, there is the right error.

Cause, in `types/constraintGenerator.ts`: `addBindingsToFreeTypes` adds only `rowNames(s.value)` if a row variable gets a value, and not the
type variables in the fields of that row. So the type of `r.b` looks new after `m`, and is quantified. With `typeNames` of the whole
row, the error is there, and the types of all examples of the repository are as before or more exact.

### 48. The type checker does not know that a type has only one variant

0.35.1. It accepts a case that the type does not have:

```quint
type One = Single(int)
val x = match Single(1) { | Other(i) => i | _ => 0 }
```

With a second variant in `One`, there is an error. Cause: `unify` first compares the types as text, and `sumFieldsToString` leaves out the row
variable. So `Single(int)` and "`Single(int)` and maybe others" are the same, and the variable stays open.

Upstream: [#2022](https://github.com/quint-co/quint/issues/2022) and [#2021](https://github.com/quint-co/quint/issues/2021) are errors of `quint verify` for a type with only one variant, since its row variable stays open. The cause is the same: with the row variable in the text of `sumFieldsToString`, no type in an example like that of [#2022](https://github.com/quint-co/quint/issues/2022) stays open.

### 49. The last assumption is not checked for its type

0.35.1. It accepts this, although an `assume` must be Boolean:

```quint
module m {
  val last = 1
  assume wrong = last
}
```

`exitAssume` in `types/constraintGenerator.ts` adds a constraint, but it is only solved together with the next definition. There is none
here. `Voting.qnt` and others in the examples end up with an assumption without a type.

### 50. Two updates of a variable are accepted if an operator ignores them

0.35.1. The effect checker finds two updates only if they are in the result of a call. With `action f(a) = one(all { a, x' = 1 })`, where `one` ignores its argument,
`f(x' = 1)` is accepted. Also for `enabled(all { a, x' = 1 })`.

### 51. The type of a variable stays open after an operator sets it

0.35.1. With `var s: Set[a]`, an operator `upd(k) = s' = Set(k)` and its use `upd("x")`, the type of `s` stays open. `s.map(k => k + 1)` is accepted,
and `quint run` fails with `[QNT500] Expected integer`.

Upstream: [#789](https://github.com/quint-co/quint/issues/789) asks to refuse type variables in the type of a `var` or `const`. Then this could not happen.

### 52. Two types without a definition are one type if they have the same name

0.35.1. Two types `T` of two modules are one type if neither has a definition, since the names are compared as text.

### 53. A record type can have a field twice after an alias

0.35.1. With `type G[r] = { foo: int | r }`, the type `G[{ foo: str }]` has two fields `foo`. Each use takes the first.

### 54. A wrong annotation of the result of a local operator is accepted

0.35.1. `def g(s: str): a = i` inside another definition is accepted if `i` is an `int`, but the checker finds that out only later.

### 55. A record type can have a field twice

0.35.1. `type T = { a: int, a: bool }` is accepted, although a record value with a field twice is an error (`QNT016`).

### 56. An exported instance can lose its constants to an import of the module with the same name

0.35.1. With `import a(N = 1) as a`, `import a as c` and `export a`, the exported `a::v` is that of the module without a value for `N`. So `quint typecheck` accepts a use of it, and
every run stops with "Uninitialized const N".

Upstream: [#1097](https://github.com/quint-co/quint/issues/1097) is also about a prefix with the name of a module.

## E. Minor

Messages, flags and files.

### 57. `quint verify --backend=tlc --out-itf` writes nothing

0.35.1. With a violation, the call says nothing about the flag, and there is no file. With Apalache, there is one.

### 58. `--out-itf` with several traces: a dot in a directory breaks the name

0.35.1. `quint run spec.qnt --n-traces=2 --out-itf=./a.json` crashes with an error of Node.js, since it tries to write to a wrong place. `a.json` works, and gives `a0.json` and `a1.json`.

`expandOutputTemplate` in `cliHelpers.ts` puts the number before the first dot of the whole path, and not of the file's name. So for `./a.json` the number comes before the `/`. A path such as `../out/a.json` or
`v1.2/a.json` has the same problem.

### 59. `quint run --invariant` does not take a list

0.35.1. `quint verify --invariant="a, b"` checks both. `quint run --invariant="a, b"` says `[QNT501] Expected a, b to be a valid expression`.

### 60. `quint typecheck` crashes after some syntax errors

0.35.1. It ends with a `TypeError` of JavaScript in place of the list of errors.

### 61. After an error in an effect, no later definition is checked

0.35.1. Not even the definitions of other modules are checked. So one has to fix the errors one by one.

### 62. The place of `Multiple updates of variable` is the variable

0.35.1. `Multiple updates of variable x` is at the declaration of `x`, and not at the action.

Upstream: [#1253](https://github.com/quint-co/quint/issues/1253) is the same problem.

### 63. `quint compile` ends with an internal error for a constant without a value

0.35.1. A constant without a value that a definition uses: internal error of `quint compile`, `[QNT404] Name 'main::m::L' not found`.

## F. Questions of intent

Quint accepts what its manual forbids, or the manual does not say what is right.

### 64. A run can be part of a condition

0.35.1, both evaluators.

```quint
module joined {
  var n: int
  action init = n' = 0
  run andTest = init.expect(n == 0) and true
  run equalTest = init == true
}
```

Both tests pass. The manual allows only values and temporal formulas in `and`, `or` and `implies`, and an operand of `==` must be a value. It is the same with `not`, the condition of `if`, and `forall` and `exists`. In an action, the effect checker refuses the
same: for `action s = init and true`, it says ``Using an action as an argument of `and` is only allowed in temporal definitions``. A `run` can be anything that a `temporal` definition can be, so nothing looks at it there.

### 65. An operator can give an operator if that comes from a parameter

0.35.1. The manual says about lambdas: "They cannot be freely assigned to values or returned as a result of an operator." Quint says `Result cannot be an operator` for
`pure def add(n) = k => k + n`, and for `pure def add(n) = plus`. But it accepts these:

```quint
module main {
  var x: int
  pure def id(a) = a
  pure def plus(k) = k + 1
  pure def apply(f, g) = { pure def h = f(g) h(1) }
  action init = x' = 0
  action step = x' = x
  invariant first = { pure def h = id(plus) h(1) } == 2
  invariant second = apply(id, plus) == 2
}
```

`quint typecheck` and `quint run` say `[ok]`. With `if (b) f(g) else f(g)` in place of `f(g)`, the message is `Can't unify different types of effects`, which does not say
what is wrong. The check looks at the effect of the body, and that of a parameter is not known to be an operator there. The type checker would be a better place for it. goint
refuses all of them (`identity`, `operator_from_parameter`).

Upstream: [#1212](https://github.com/quint-co/quint/issues/1212) asks for the check in the type checker. Its example is refused by now, but the issue is still open. New here: the cases that are still accepted.

### 66. TLC accepts `allLists`

0.35.1. The manual says of `allLists`: "Like other infinite sets, this is not supported in any execution/verification form." `quint run` and Apalache refuse it, but
`quint verify --backend=tlc` answers `log.in(Set(1, 2).allLists())` and `Set([1]).subseteq(Set(1, 2).allLists())`. Either TLC should refuse it as well, or the manual should
allow what works.

### 67. The two evaluators disagree

Probably worth one issue together, as a question of what is intended.

| Expression | TypeScript | Rust |
|---|---|---|
| `Set(1, 2).exists(x => x == 2 or 1 / 0 == x)` | `[QNT503]` | `true` |
| `7 % 0` | `[QNT501]` | `[QNT503]`, as for `7 / 0` in both |
| `Int.size()` | `[QNT514]` | `[QNT501]` |

On the first one: TypeScript evaluates the condition for every element, and Rust stops at the first hit. `forall` is the same.
With `x == 1` in place of `x == 2`, Rust gives the error too, so its answer depends on the order in which it visits the set.

### 69. `enabled` and temporal definitions are accepted in actions

0.35.1.

```quint
module mode {
  var x: int
  temporal done = x == 3
  temporal back = x' = 0
  action init = x' = 0
  action up = all { x < 3, x' = x + 1 }
  val can = enabled(up)
  action ifPossible = all { enabled(up), up }
  action ifDone = all { done, x' = 0 }
  action step = any { ifPossible, ifDone }
  temporal goesOn = weakFair(ifPossible, x) and always(enabled(back))
}
```

`quint typecheck` accepts all of it. The manual says that "`enabled(A)` is an expression in the Temporal mode" and that its argument "must be in the Action mode", as for `weakFair` and `strongFair`. A `temporal` definition has the Temporal mode, whatever is in it,
and "action mode and temporal mode are incomparable". So `can`, `ifPossible`, `ifDone` and `goesOn` should be mistakes. The effect checker looks only at the effects of what is in a definition: that of `enabled` is only to read the state, and `done` and `back` have no temporal
effect at all. In the same way, `val v = always(true)` is accepted, and `next(t)` in an action, if it is in the value of a `match`, as in `match next(t) { ... }`, and no case uses what the variant holds. What follows a `nondet` can be `enabled(A)` or `next(x) == i`, though the manual says that it must be an action.

With `enabled` in an action, `quint typecheck` finds nothing, but `quint run` stops with `Runtime error` (both evaluators). goint refuses all of these.

Upstream: [#450](https://github.com/quint-co/quint/issues/450) is about the same check: an action operator in a `temporal` definition is accepted. New here: the other direction, and `enabled`.

## Not bugs

Differences that need no report, so that nobody looks into them again.

- `fold` over a set goes through it in another order in each evaluator, and in TLC. The documentation says that the order is not specified.
- `range(5, 2)` is `[5, 4, 3]` in TypeScript and `[]` in Rust. The documentation says that this is undefined.
- `1.to(70).powerset().size()` is a number in TypeScript, and a clear `[QNT601]` about the limit in Rust.
- `-3.in(Int)` is a type error, since it reads as `-(3.in(Int))`. Surprising, but a matter of precedence.
- `quint compile` cut its output to 64 KiB in a pipe. Fixed in 0.35.1.
