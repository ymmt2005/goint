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
