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

goint gives `false` for `Int` and `Nat`, and the same as Quint for the last one.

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
`quint run` ignores every `assume`. goint checks those of all modules and instances that the program uses.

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

- `range(5, 2)` is `[5, 4, 3]` in TypeScript and `[]` in Rust. The documentation says that this is undefined.
- `1.to(70).powerset().size()` is a number in TypeScript, and a clear `[QNT601]` about the limit in Rust.
- `-3.in(Int)` is a type error, since it reads as `-(3.in(Int))`. Surprising, but a matter of precedence.
- `quint compile` cut its output to 64 KiB in a pipe. Fixed in 0.35.1.
