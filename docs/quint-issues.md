# Memos: problems in Quint to report upstream

None of these is reported yet.
Found by comparing goint with Quint 0.35.0, and run again on **0.35.1** on 2026-12-26 with `quint repl --backend=typescript` and
`--backend=rust`.
A short search of the issues of `quint-co/quint` found no report of them. Search again before filing.

## Bugs

### 1. A nested call of an operator gives a wrong value

Both evaluators. The most serious one: `quint run` and `quint verify --backend=tlc` contradict each other.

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

### 2. A built-in operator cannot be passed by its name

Both evaluators, although the type checker accepts it.

```quint
[1, 2, 3].foldl(0, iadd)                  // want 6
Set(Set(1), Set(2)).map(getOnlyElement)   // want Set(1, 2)
```

- TypeScript: `[QNT404]: Unknown builtin iadd`.
- Rust: `Fatal error from Rust evaluator: not implemented: Unknown builtin name: iadd`, then `[QNT000]`.
  This also ends the whole REPL session.

The notes of 0.35.1 say that `quint verify` now handles exactly this case, `S.map(getOnlyElement)`. So it seems to be meant to work.

### 3. `range` loses precision in TypeScript

Above 2^53, both the values and the length are wrong.

```quint
range(9007199254740993, 9007199254740996)
```

- TypeScript: `[9007199254740992, 9007199254740992, 9007199254740992, 9007199254740992]`, 4 elements.
- Rust: `[9007199254740993, 9007199254740994, 9007199254740995]`, which is right.

Above 2^63, TypeScript gives an empty list: `range(9223372036854775806, 9223372036854775809)` is `[]`. Rust gives the 3 elements.

Cause: `case 'range'` in `runtime/impl/builtins.js` converts both limits with `Number(...)`.

### 4. `isFinite` is true for infinite sets

Both evaluators, against the documentation of `isFinite` in `builtin.qnt`, which has the example `assert(!Nat.isFinite())`.

| Expression | TypeScript and Rust |
|---|---|
| `Int.isFinite()`, `Nat.isFinite()` | `true` |
| `Int.powerset().isFinite()` | `true` |
| `Set(1).setOfMaps(Int).isFinite()` | `true` |

It is the same with `tuples(Int, Set(1)).isFinite()`, for which TLC says `false`. goint gives `false` for `Int` and `Nat`, and the same as the
evaluators for `setOfMaps` and `tuples`.

### 5. TypeScript lists a huge set to look for it in a small one

```quint
1.to(1073741824).in(Set(Set(1), Set(1, 2)))
```

- TypeScript: no answer after 30 seconds.
- Rust: `false` after a few seconds at most.

With `Set(1, 2).powerset()` on the right side, TypeScript gives `false` at once too. The sizes differ, so there is no need to list the
elements.

### 6. A valid `and` is taken for a name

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

### 7. A type with parameters loses them if the right side is one name

0.35.1.

```quint
type Id = int
type Tagged[t] = Id
val tag: Tagged[str] = 1    // too many arguments supplied: Tagged only accepts 0 parameters
```

Cause: `exitTypeSumDef` in `ToIrListener.ts` makes the alias for `type T = A` without `params`. goint keeps the parameters.

### 8. `quint run` merges two instances of a module inside other instances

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

### 9. `quint compile` confuses an imported variable with a private one of an instance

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

### 10. An exported instance loses its constants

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

If `A` also has `import M as p`, there is no error. Then the names that `export m.*` exports silently stand for the copy of `p`.

### 11. Smaller problems with modules

All in 0.35.1.

- A module that is imported by two ways, once with a prefix, has its variables twice in `quint compile`: `t::x` and `x` for
  `import P as t` beside `import B.*`, where `B` has `import P.*`. The checker for effects and `quint run` have one `x`.
- Two modules `P1` and `P2` that each have a `var x`, imported only by other modules, are taken for one variable:
  `[QNT202]: Multiple updates of variable x`.
- `import M(N = 1).*` beside `import M(N = 2).*`: `quint run` silently takes the last one, and `quint compile` ends with an internal error,
  `[QNT102] Module with name 'main::M' was already defined`.
- A constant without a value that a definition uses: internal error of `quint compile`, `[QNT404] Name 'main::m::L' not found`.
- `import M(N = 1) as a` and `import M(N = a::n) as b` is called a cycle (`QNT099`), although `a` does not need `b`. `graphAddImports` adds
  all imports of `M`, and not only the one that the name comes from.
- With `import a as p`, `import c as p` and `export p`, only the names of `c` are exported.
- With `import a(N = 1) as a`, `import a as c` and `export a`, the exported `a::v` is that of the module without a value for `N`. So `quint typecheck` accepts a use of it, and
  every run stops with "Uninitialized const N".
- `import lib(N = 1, N = 2) as L` is accepted. `L::N` is 2 in TypeScript, and 1 in Rust.

### 12. `assume` is ignored in an instance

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

### 13. The type checker forgets the annotation of a generic parameter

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

### 14. The type checker takes the type of a field for generic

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

### 15. The type checker does not know that a type has only one variant

0.35.1. It accepts a case that the type does not have:

```quint
type One = Single(int)
val x = match Single(1) { | Other(i) => i | _ => 0 }
```

With a second variant in `One`, there is an error. Cause: `unify` first compares the types as text, and `sumFieldsToString` leaves out the row
variable. So `Single(int)` and "`Single(int)` and maybe others" are the same, and the variable stays open.

### 16. The last assumption is not checked for its type

0.35.1. It accepts this, although an `assume` must be Boolean:

```quint
module m {
  val last = 1
  assume wrong = last
}
```

`exitAssume` in `types/constraintGenerator.ts` adds a constraint, but it is only solved together with the next definition. There is none
here. `Voting.qnt` and others in the examples end up with an assumption without a type.

### 17. A constructor gets the type of another module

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

### 18. Smaller problems of the type checker

All in 0.35.1. The first two refuse what is right, and the others accept what is wrong.

- An operator inside an expression has only one type if it has an annotation: `{ pure def id(x: a): a = x (id(1), id("s")) }` is an
  error, and it is none without the annotation. `typeForName` returns the annotation without new variables. A comment in `collector.ts` (`#1013`) says that
  something breaks if a definition of a module keeps its annotation, which could be the same.
- With `type T` and `const c: T` in a module `M`, and `import M as N` in another one, `N::c == d` is an error for `const d: N::T`: `Couldn't
  unify uninterpreted type T with different type`. The names are compared as text.
- For the same reason, two types `T` of two modules are one type if neither has a definition.
- With `type G[r] = { foo: int | r }`, the type `G[{ foo: str }]` has two fields `foo`. Each use takes the first.
- With `var s: Set[a]`, an operator `upd(k) = s' = Set(k)` and its use `upd("x")`, the type of `s` stays open. `s.map(k => k + 1)` is accepted,
  and `quint run` fails with `[QNT500] Expected integer`.
- `def g(s: str): a = i` inside another definition is accepted if `i` is an `int`, but the checker finds that out only later.
- `type T = { a: int, a: bool }` is accepted, although a record value with a field twice is an error (`QNT016`).
- After some syntax errors, `quint typecheck` ends with a `TypeError` of JavaScript in place of the list of errors.

### 19. An action passes as an invariant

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

### 20. An action that does not set a variable is accepted

0.35.1. The most serious one of the effect checker, since it lets a wrong spec pass:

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

### 21. Correct actions are refused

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

### 22. `oneOf` without a `nondet` is accepted after another `nondet`

0.35.1. `[QNT203]` is there to refuse this, but it does not:

```quint
action step = { nondet i = Set(1).oneOf()
  x' = Set(2, 3).oneOf() }
```

The Rust evaluator picks a value. The TypeScript one ends with `[QNT000]: Unknown stateful op`. Without the line with `nondet`, both refuse it.

Cause: `NondetChecker` keeps the qualifier of the last definition that it entered, and does not go back at its end. Possible fix: restore it in `exitOpDef`.

### 23. Smaller problems of the effect checker

All in 0.35.1.

- After the first error in an effect, no later definition is checked, not even those of other modules. So one has to fix the errors one by one.
- `Multiple updates of variable x` is at the declaration of `x`, and not at the action.
- It finds two updates only if they are in the result of a call. With `action f(a) = one(all { a, x' = 1 })`, where `one` ignores its argument,
  `f(x' = 1)` is accepted. Also for `enabled(all { a, x' = 1 })`.
- Each `then` and `reps` counts as reading the state, so `pure def f(q) = true.then(true)` is an error. `expect` forgets what its second argument
  reads. Their signatures in `builtinSignatures.ts` have the variable `r` for this in the result only, or not at all.
- With deep nesting, it ends with `Maximum call stack size exceeded`.

### 24. An empty `--invariant` checks nothing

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

### 25. Negative numbers: `/` and `%` depend on the command

0.35.1. The most serious one beside number 1, since `quint run` and `quint verify` contradict each other in ordinary specs.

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

### 26. A `Map` with the same key twice has three values

0.35.1. No command says that something is wrong.

| | `quint run`, `quint repl` | `--backend=tlc` | `--backend=apalache` |
|---|---|---|---|
| `Map(1 -> 5, 1 -> 3).get(1)` | 3, the last one | 3, the first one in the order of TLC. For strings, that is the one which appears first in the program | 5, the first one |
| `Map(1 -> 3, 1 -> 5).get(1)` | 5 | 3 | 3 |

This is easy to write by accident, as in `Map(payer -> -1, payee -> 1)` where both are the same. `setToMap` with several values for a key has the same
problem, and there even the two evaluators differ. It should be an error.

### 27. `quint test`: an action that is an argument runs before the body

0.35.1, both evaluators.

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

`directTest` passes. `passedTest` fails with `[QNT502] Variable n not set`: the call evaluates `inc` once, and the body only sees its value `true`. So the
second state of the `then` has no variables. `quint verify` puts the action in place of the parameter, so a specification can mean two things.

The same happens with a variable that the operator assigns to. With `action change(v, e) = v' = e`, `run aTest = init.then(change(n, 5)).expect(n == 5)` stops with "Variable n
not set" in both evaluators. Without the `expect`, the test passes, although `n` never gets a value: the trace has a variable `v` instead. `quint run` with the step
`change(n, 5)` stops with the same mistake, but only when the second step reads `n`. The effect checker accepts it, and `quint verify --backend=tlc` runs it.

### 28. `quint test` in Rust runs a local action only once

0.35.1. With the module of 27:

```quint
run localActionTest = { action go = inc init.then(go).then(go) }.expect(n == 2)
```

Rust fails with `[QNT502] Variable n not set`, since the second `go` only gives the value of the first. TypeScript passes.

### 29. `nondet` with a set of tuples of tuples

0.35.1.

```quint
run nestTest = { nondet x = tuples(tuples(1.to(2), 1.to(2)), 1.to(2)).oneOf() n' = x._2 }
```

TypeScript says `[QNT501] Internal error: too few positions. Report a bug.` Rust crashes. `bounds` has one number for each part of the outer tuple, and `pick`
needs one for each part of the inner ones.

The other way round, a map without keys needs none, and the next part gets its number, which is always 0. So the next part is always the first element, with both
evaluators and without a message. `quint run --invariant=small` finds no violation here, and `n` can be 20:

```quint
module m {
  var n: int
  action init = { nondet p = tuples(Set().setOfMaps(1.to(5)), 1.to(20)).oneOf() n' = p._2 }
  action step = n' = n
  val small = n <= 5
}
```

### 30. `quint test` in Rust crashes for a "test" without a Boolean value

0.35.1. For `pure def defTest = 3`, or a definition with parameters whose name ends with `Test`, the Rust evaluator panics with `Expected boolean`, and `quint
test` reports a failed test. TypeScript ignores such definitions.

### 31. `quint run` crashes or says `[violation]` if the initial action is not possible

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

### 32. `quint run --invariant` does not take a list

0.35.1. `quint verify --invariant="a, b"` checks both. `quint run --invariant="a, b"` says `[QNT501] Expected a, b to be a valid expression`.

### 33. Rust: the parts of a random map of maps depend on each other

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

### 34. A `nondet` in a value is accepted, and then the commands disagree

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

### 35. `quint verify` crashes for a second name of an operator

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

### 36. Rust: a powerset cannot look for a set that is not listed yet

0.35.1. `Set(1).powerset().contains(1.to(2))` is `false` in TypeScript. In Rust, it ends the run: `[QNT500] contains not implemented for PowerSet(Set({Int(1)}))`. The same
happens with every argument that Rust keeps as a description, such as `[1].indices()`, `tuples(...)`, `S.setOfMaps(T)` or another powerset. A set that is written out, or a
union, is fine.

### 37. `quint verify` fails for a lambda with two `_`

0.35.1. `Set(1).fold(0, (_, _) => 1)` is accepted by `quint typecheck`, `quint run` and `quint test`. `quint verify` and `quint compile --target=tlaplus` say:
`Internal error while flattening [QNT101] Conflicting definitions found for name '__16' in module 'main'`.

### 38. `quint test`: a way of `any` that fails after `then` leaves its state behind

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

### 39. A value inside a block that gives an operator keeps its first value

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

### 40. TypeScript: a call into another instance of the same module changes the constants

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

### 41. An operator can give an operator if that comes from a parameter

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

### 42. A local value that is first used in a later state has the value of that state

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

### 43. A run can be part of a condition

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

### 44. `--out-itf` with several traces: a dot in a directory breaks the name

0.35.1. `quint run spec.qnt --n-traces=2 --out-itf=./a.json` crashes with an error of Node.js, since it tries to write to a wrong place. `a.json` works, and gives `a0.json` and `a1.json`.

`expandOutputTemplate` in `cliHelpers.ts` puts the number before the first dot of the whole path, and not of the file's name. So for `./a.json` the number comes before the `/`. A path such as `../out/a.json` or
`v1.2/a.json` has the same problem.

### 45. `quint verify --backend=tlc --out-itf` writes nothing

0.35.1. With a violation, the call says nothing about the flag, and there is no file. With Apalache, there is one.

### 46. TLC accepts `allLists`

0.35.1. The manual says of `allLists`: "Like other infinite sets, this is not supported in any execution/verification form." `quint run` and Apalache refuse it, but
`quint verify --backend=tlc` answers `log.in(Set(1, 2).allLists())` and `Set([1]).subseteq(Set(1, 2).allLists())`. Either TLC should refuse it as well, or the manual should
allow what works.

### 47. TLC takes the empty set for `apalache::generate`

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

## The two evaluators disagree

Probably worth one issue together, as a question of what is intended.

| Expression | TypeScript | Rust |
|---|---|---|
| `Set(1, 2).exists(x => x == 2 or 1 / 0 == x)` | `[QNT503]` | `true` |
| `7 % 0` | `[QNT501]` | `[QNT503]`, as for `7 / 0` in both |
| `Int.size()` | `[QNT514]` | `[QNT501]` |

On the first one: TypeScript evaluates the condition for every element, and Rust stops at the first hit. `forall` is the same.
With `x == 1` in place of `x == 2`, Rust gives the error too, so its answer depends on the order in which it visits the set.

## Not bugs

Differences that need no report, so that nobody looks into them again.

- `fold` over a set goes through it in another order in each evaluator, and in TLC. The documentation says that the order is not specified.
- `range(5, 2)` is `[5, 4, 3]` in TypeScript and `[]` in Rust. The documentation says that this is undefined.
- `1.to(70).powerset().size()` is a number in TypeScript, and a clear `[QNT601]` about the limit in Rust.
- `-3.in(Int)` is a type error, since it reads as `-(3.in(Int))`. Surprising, but a matter of precedence.
- `quint compile` cut its output to 64 KiB in a pipe. Fixed in 0.35.1.
