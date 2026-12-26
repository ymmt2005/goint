/// The cases of the conformance suite for the search. Each module that ends in _model is
/// a case, with the actions init and step. `go run ./internal/conformance/gen` records what TLC
/// finds: the number of states, and which properties are false in some state.
///
/// Modules that end in _mistake have a mistake that shows only in some states, or run
/// for too long. `gen` only compiles them, and the tests of goint say what must happen.
///
/// `gen` looks for `module x {` and `  val x` at the start of a line. Every such val is a
/// property.

/// Every way to nest choices, conditions and assignments.
module choices_model {
  var x: int
  var y: int
  var log: List[int]

  action init = {
    nondet a = Set(0, 1).oneOf()
    any { all { x' = a, y' = 0, log' = [] }, all { a == 1, x' = 5, y' = a, log' = [a] } }
  }
  action keep = all { y' = y, log' = log }
  action step = any {
    all { x < 3, x' = x + 1, keep },
    // The same step twice gives one state.
    all { x < 3, x' = x + 1, keep },
    // A guard after the assignments.
    all { x' = x - 1, keep, x > 0 },
    // No element, so no step.
    { nondet i = Set(1, 2).filter(i => i > x + 5).oneOf() all { x' = i, keep } },
    all {
      any { x' = 0, x' = 4 },
      { nondet b = 1.to(2).oneOf() if (b == x) y' = b else all { y < 2, y' = y + 1 } },
      log' = if (log.length() < 2) log.append(x) else log,
    },
    { val z = x + y all { z == 4, any { x' = z, x' = y }, val w = z * 2 all { y' = w % 3, log' = [w] } } },
  }
  val small = x <= 4
  val logIsShort = log.length() <= 2
  val alwaysLow = x + y < 7
}

/// Actions as arguments, which run again before an outer run of them is done.
module arguments_model {
  var a: int
  var b: int
  var c: int

  action both(first: int => bool, second: int => bool): bool = {
    nondet i = 0.to(2).oneOf()
    all { first(i), second(i + 1) }
  }
  action twice(f: (str, int) => bool): bool = any {
    all { a < 2, f("a", a + 1) },
    { nondet i = 0.to(1).oneOf() all { f("b", a - i), a >= i } },
    all { b > 0, f("c", a) },
  }
  action assignTo(name: str, i: int): bool = all {
    a' = if (name == "a") i else a,
    b' = if (name == "b") i else b,
    c' = if (name == "c") i else c,
  }
  action init = all { a' = 0, b' = 0, c' = 0 }
  action step = any {
    twice(assignTo),
    twice((name, i) => {
      nondet j = Set(i, i + 2).oneOf()
      all { a' = (a + j) % 4, any { b' = i, b' = j % 4 }, c' = if (name == "c") j else 0 }
    }),
    all { both(i => a' = i, i => b' = i), c' = c },
    all { both(i => any { a' = i, a' = b }, i => any { b' = i, b' = 3 - i }), c' = 1 },
  }
  val sum = a + b + c <= 8
  val differ = a != 3 or b != 3 or c != 3
}

/// Variables that no step reads.
module ghosts_model {
  var n: int
  var last: { from: int, by: int }
  var seen: Set[int]
  action init = all { n' = 0, last' = { from: 0, by: 0 }, seen' = Set() }
  action step = any {
    { nondet by = 1.to(3).oneOf() all { n' = (n + by) % 7, last' = { from: n, by: by }, seen' = Set(n) } },
    all { n == 3, n' = n, last' = last, seen' = seen.union(Set(9)) },
    all { n == 6, n' = 0, last' = { ...last, by: 0 }, seen' = seen },
  }
  val lastIsTrue = last.by != 0 implies (last.from + last.by) % 7 == n
  val neverNine = not(seen.contains(9))
}

/// Constants, instances, sum types and maps.
module leases {
  const WORKERS: Set[str]
  const CHECKED: bool
  type Lease = Free | Held({ by: str, left: int })
  type Phase = Idle | Working | Done
  var lease: Lease
  var phases: str -> Phase
  // Who wrote, and whether that worker had the lease.
  var writes: List[(str, bool)]
  pure def holds(l: Lease, w: str): bool = match l { | Held(h) => h.by == w | _ => false }
  action init = all { lease' = Free, phases' = WORKERS.mapBy(_ => Idle), writes' = [] }
  action step = any {
    all {
      match lease {
        | Free => all { false, lease' = lease }
        | Held(h) => lease' = if (h.left > 0) Held({ ...h, left: h.left - 1 }) else Free
      },
      phases' = phases, writes' = writes,
    },
    {
      nondet w = WORKERS.oneOf()
      any {
        all {
          lease == Free, phases.get(w) == Idle, lease' = Held({ by: w, left: 1 }),
          phases' = phases.set(w, Working), writes' = writes,
        },
        all {
          phases.get(w) == Working, not(CHECKED) or holds(lease, w), writes.length() < 3,
          writes' = writes.append((w, holds(lease, w))), phases' = phases.setBy(w, _ => Done), lease' = if (holds(lease, w)) Free else lease,
        },
      }
    },
  }
  val holderWrites = WORKERS.forall(w => phases.get(w) == Working implies lease == Free or WORKERS.size() == 1 or holds(lease, w))
  val onceEach = writes.length() == writes.foldl(Set(), (s, e) => s.union(Set(e._1))).size()
  val onlyHolders = writes.select(e => not(e._2)).length() == 0
}
module leases_checked_model { import leases(WORKERS = Set("a", "b", "c"), CHECKED = true).* }
module leases_unchecked_model { import leases(WORKERS = Set("a", "b", "c"), CHECKED = false).* }

/// Sets that are only described, as values of a state and as choices.
module sets_model {
  var s: Set[int]
  var f: int -> bool
  var pair: (int, Set[int])
  action init = all { s' = 1.to(2), f' = Map(), pair' = (0, 3.to(2)) }
  action step = any {
    { nondet t = 1.to(3).powerset().oneOf() all { s' = t, f' = f, pair' = pair } },
    { nondet g = Set(1, 2).setOfMaps(Bool).oneOf() all { f' = g, s' = s, pair' = pair } },
    { nondet p = tuples(1.to(2), Set(Set(1), 1.to(1), 1.to(2))).oneOf() all { pair' = p, s' = s, f' = f } },
  }
  val twoIsThere = 2.in(s) or f == Map() or pair._1 == 0
  val pairIsSmall = pair._2.subseteq(1.to(2))
}

/// Sets of maps and tuples that nobody can list, as in a type invariant.
module types_model {
  var m: str -> int
  var p: (int, int)
  action init = all { m' = Map("a" -> 0), p' = (0, 0) }
  action step = all { m.get("a") < 3, m' = m.setBy("a", x => x + 1), p' = (p._1 - 1, p._2 + 1) }
  val typeOk = m.in(Set("a").setOfMaps(Int)) and p.in(tuples(Int, Nat))
  val typeWrong = p.in(tuples(Nat, Int))
}

/// Definitions inside expressions whose operator argument calls them again. The
/// evaluators of Quint give wrong values here, so TLC decides.
module locals_model {
  var n: int
  var m: int
  action init = all { n' = 10, m' = 0 }
  action step = {
    def withRest(x: int, rest: int => int): int = { rest(x + 1) + x }
    action pick(x: int, next1: int => bool): bool = {
      nondet i = Set(x, x + 1).oneOf()
      any { next1(i), all { i == 11, next1(i + x) } }
    }
    action each(x: int, set1: int => bool, y: int): bool = {
      nondet i = Set(x, x + 1).oneOf()
      any { set1(i), all { i > x, set1(i + y) } }
    }
    any {
      all { n < 13, pick(1, i => all { n' = n + i, m' = withRest(n, y => withRest(y + i, z => z)) }) },
      // The second call runs before the first one is over.
      all { n == 11, each(1, i => n' = i, 20), each(5, i => m' = i, 30) },
    }
  }
  def total = {
    def withRest(x: int, rest: int => int): int = { rest(x + 1) + x }
    withRest(n, y => withRest(y, z => z))
  }
  val not33 = total != 33
  val not34 = total != 34
  val not42 = m != 42
}

/// Parameters that stand for a variable to assign to.
module targets_model {
  var a: int
  var b: int
  action setTo(e: int, v: int): bool = v' = e
  action first(v: int, e: int): bool = v' = e
  action through(x: int, v: int): bool = first(v, x + 1)
  action init = all { a' = 0, b' = 0 }
  action step = any {
    all { setTo(1, a), first(b, 2) },
    all { a < 3, through(b, a), through(a, b) },
    all { b == 4, first(a, 0), setTo(b + 3, b) },
    { action here(v: int, e: int): bool = v' = e all { b == 7, here(b, a), here(a, 9) } },
  }
  val not2 = b != 2
  val not9 = a != 9
  val small = b < 8
}

/// Actions as arguments that are Booleans, and choices in conditions.
module conditions_model {
  var x: int
  var y: int
  action keep(a: bool): bool = all { x < 6, a, y' = y }
  def same(a) = a
  action maybe(c: bool, a: bool): bool = if (c) all { a, y' = 0 } else all { x' = 0, y' = y + 1 }
  action wrap(f: int => bool, a: bool): bool = any { all { f(x), a, y' = y }, all { x > 100, a, y' = 0 } }
  action advance = x' = x + 1
  action seq2(f: int => bool): bool = all { f(1), f(2) }
  action init = all { x' = 0, y' = 0 }
  action step = any {
    keep(x' = x + 1),
    keep(any { x' = x + 2, all { x == 3, x' = 10 } }),
    all { y < 3, maybe(x < 4, same(advance)) },
    wrap(i => i == 10, { nondet j = Set(20, 30).oneOf() x' = j }),
    all { x == 20 and { nondet i = Set(1, 2).oneOf() i > 1 }, x' = 21, y' = y },
    all { x == 20 and { nondet i = Set(1, 2).oneOf() i > 2 }, x' = 22, y' = y },
    all { x == 21, not({ nondet i = Set(1).exclude(Set(1)).oneOf() i > 0 }), x' = 23, y' = y },
    all { x == 23, x' = if ({ nondet i = Set(1, 2).oneOf() i > 1 }) 24 else 25, y' = y },
    // The second call runs before the first one is over, and must not change its i and j.
    all { x == 24, x' = 26, y' = y, seq2(i => { nondet j = Set(i, i + 10).oneOf() any { 10 / (i + 9 - j) > 0, i > 0 } }) },
  }
  val not21 = x != 21
  val not22 = x != 22
  val not23 = x != 23
  val not25 = x != 25
  val not26 = x != 26
  val low = y < 3
}

/// Actions that run twice in one step, where the second run starts before the first one is over.
module twice_model {
  var x: int
  pure val pairs = Map((1, 5) -> true, (1, 6) -> true, (2, 7) -> true)
  action both(a: bool): bool = all { a, a, x' = x + 1 }
  // Only 3 of the 6 pairs are keys of the map.
  action pair = { nondet i = Set(1, 2).oneOf() nondet j = (if (i == 1) Set(5, 6) else Set(7)).oneOf() pairs.get((i, j)) }
  action init = x' = 0
  action step = any {
    all { x < 3, both({ nondet i = Set(1, 2).oneOf() nondet j = (if (i == 1) Set(5, 6) else Set(7)).oneOf() pairs.get((i, j)) }) },
    all { x == 3, pair, pair, x' = 10 },
    {
      action here = { nondet i = Set(1, 2).oneOf() nondet j = (if (i == 1) Set(5, 6) else Set(7)).oneOf() pairs.get((i, j)) }
      all { x == 10, here, here, x' = 20 }
    },
  }
  val not20 = x != 20
}

/// A step that takes the elements of sets in their order, from definitions whose results are kept.
module order_model {
  var x: int
  var s: Set[int]
  pure def subsets(k: int): Set[Set[int]] =
    if (k < 15000) Set(k, k + 1).union(Set(k % 7)).powerset() else Set(k, k + 1, k + 2).powerset()
  action init = { nondet i = 0.to(19999).oneOf() all { x' = i, s' = Set() } }
  action step = { nondet t = subsets(x).oneOf() all { x > 19900, s == Set(), s' = t, x' = 0 } }
  val noPair = not(s.contains(19950) and s.size() == 2 or s.contains(19951) and s.size() == 1)
}

/// A property that asks for a huge set in the result of such a definition.
module huge_mistake {
  var x: int
  pure def subsets(k: int): Set[Set[int]] =
    if (k < 15000) k.to(k + 11).union(Set(k + 12, k + 13)).powerset() else Set(k, k + 1, k + 2).powerset()
  action init = { nondet i = 0.to(19999).oneOf() x' = i }
  action step = x' = x
  val holds = not(1.to(1073741824).in(subsets(x)))
}

/// Levels with hundreds of states. Most have several states before them, and variables
/// that no step reads.
module wide_model {
  var at: (int, int)
  var last: str
  var crossed: bool
  action init = all { at' = (0, 0), last' = "", crossed' = false }
  action move(dx: int, dy: int, name: str): bool = all {
    val x = at._1 + dx
    val y = at._2 + dy
    all { x <= 40, y <= 40, at' = (x, y) },
    last' = name,
    crossed' = (crossed or at._1 == at._2 and at._1 > 0),
  }
  action step = any {
    move(1, 0, "right"),
    move(0, 1, "up"),
    { nondet i = 1.to(3).oneOf() move(i, 3 - i, "jump") },
    move(1, 0, "right again"),
  }
  val nearStart = at._1 + at._2 < 60
  val neverCrossed = not(crossed)
  val inside = at._1 <= 40 and at._2 <= 40
}

/// Many states of one level have a mistake in the step. The first one counts.
module step_mistake {
  var a: int
  var b: int
  action init = { nondet i = 0.to(199).oneOf() all { a' = i, b' = 0 } }
  action step = all { a' = a, b' = 100 / (a % 37 - 21) }
  val early = 100 / (a - 50) != -5
  val late = 100 / (a - 50) != 5
  val same = a != 50
}

/// The mistake is in an argument that the operator does not use.
module argument_mistake {
  var a: int
  var b: int
  action act(i: int): bool = all { a' = 1, b' = i }
  action one(f: int => bool, x: int): bool = f(0)
  action init = all { a' = 0, b' = 0 }
  action step = any { all { b < 3, b' = b + 1, a' = a }, one(act, 10 / (b - 2)) }
}

/// The same, with an operator that is only another name.
module name_mistake {
  var a: int
  action act(i: int): bool = a' = i
  action zero = a' = 0
  action named(f: int => bool, x: int): bool = zero
  action init = a' = 0
  action step = named(act, 10 / a)
}

module init_mistake {
  var a: int
  action init = a' = 1 / 0
  action step = a' = a
}

module nothing_mistake {
  var a: int
  action init = all { false, a' = 0 }
  action step = a' = a
}

/// Runs for days.
module endless_mistake {
  var a: int
  action init = a' = 0
  action step = { nondet x = 1.to(1099511627776).oneOf() all { x == 0, a' = x } }
  val slow = 1.to(1099511627776).forall(x => x > a)
}

/// The same with loops of other kinds.
module endless2_mistake {
  var a: int
  action init = a' = 0
  action step = all { not({ nondet x = 1.to(1099511627776).oneOf() x > -1 and 10 / x < 0 }), a' = 1 }
  def test(x: int): bool = x > a
  def every(f: int => bool): bool = 1.to(1099511627776).forall(f)
  val slow = every(test)
}

/// The same with few steps that are slow themselves.
module endless3_mistake {
  var a: int
  action init = a' = 0
  action step = { nondet x = 1.to(100000).oneOf() all { slowSum(x) == 0, a' = x } }
  def slowSum(x: int): int = (0.to(1000000).union(Set(-x)).size())
  val slow = 1.to(100000).forall(x => 0.to(1000000).union(Set(a - x)).size() > 0)
}

/// A choice in a condition, which fails for the second element.
module choice_mistake {
  var a: int
  action init = a' = 0
  action step = a' = if ({ nondet x = Set(1, 2).oneOf() 10 / (2 - x) > 5 }) 1 else 2
}

/// The first step leads to more states than a limit allows.
module many_mistake {
  var a: int
  action init = a' = 0
  action step = { nondet x = 1.to(1099511627776).oneOf() a' = x }
}
