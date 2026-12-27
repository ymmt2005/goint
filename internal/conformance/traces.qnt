// Runs whose states and messages do not depend on random choices. quint test writes their traces in the format ITF, and prints the messages of q::debug.

module inner {
  type Kind = Idle | Holds({ a: int, b: Set[int] }) | Pair((int, bool))
  const N: int
  var kind: Kind
  pure val twice = q::debug("twice", 2 * N)
}

// quint run runs this one, with both invariants. Each step is the only one, and the states come again.
module toggle {
  var n: int
  val seen = q::debug("seen", n)
  val constant = q::debug("constant", n * 0)
  action init = n' = q::debug("start", 0)
  action step = any {
    all { seen == 0, n' = 1 },
    all { seen == 1, q::debug("back", n) == 1, n' = 0 },
  }
  invariant low = seen < 9 and seen + constant >= 0
  invariant also = q::debug("also", seen) >= 0
}

module traces {
  import inner(N = 3) as i

  var n: int
  var big: int
  var text: str
  var sets: Set[Set[int]]
  var tuple: (int, str, bool)
  var list: List[{ x: int, y: List[int] }]
  var maps: int -> (str -> Set[bool])
  var pairs: (int, int) -> int

  val doubled = q::debug("doubled", n + n)
  def plus(k) = q::debug("plus", n + k)

  action init = all {
    n' = q::debug("start", 0),
    big' = -(2^70),
    text' = "a \ and é",
    sets' = Set(),
    tuple' = (1, "", false),
    list' = [],
    maps' = Map(),
    pairs' = tuples(1.to(2), 1.to(2)).mapBy(((x, y)) => x * y),
    i::kind' = i::Idle,
  }

  action change(k, kind) = all {
    n' = n + k,
    big' = big + 1,
    text' = text,
    sets' = 1.to(3).powerset(),
    tuple' = (k, "x", true),
    list' = list.append({ x: k, y: [n, k] }),
    maps' = maps.put(k, Map("t" -> Set(true, false), "e" -> Set())),
    pairs' = pairs,
    i::kind' = kind,
  }

  run valuesTest = init.then(change(1, i::Holds({ a: 1, b: Set(3, 1) }))).then(change(-2, i::Pair((4, true))))
  run oneStateTest = init

  // A value that a definition keeps has one message for each state. The arguments of a call come before its body.
  run messagesTest = init
    .then(all { q::debug("in all", n) == 0, doubled + doubled >= 0, change(q::debug("argument", 5), i::Idle) })
    .then(all { doubled + doubled > 0, plus(1) + plus(2) > 0, i::twice + i::twice == 12, change(q::debug(n + 1), i::Idle) })

  // The part that is not possible has messages, too. Only one part is possible, but Quint takes them in a random order. So there is only one before.
  run conditionsTest = init.then(all {
    if (q::debug("condition", n == 0)) q::debug("then", true) else q::debug("else", false),
    not(q::debug("left", false) and q::debug("right", true)),
    q::debug("a", true) or q::debug("b", true),
    Set(1, 2, 3).exists(x => q::debug("exists", x) > 5) == false,
    Set(1, 2, 3).filter(x => q::debug("filter", x) > 5) == Set(),
    [1, 2, 3].foldl(0, (s, x) => q::debug("fold", s + x)) == 6,
    { val z = q::debug("local", 1) z + z == 2 },
    change(1, i::Idle),
  })

  // A constant has a message for each evaluation, too, unless a definition keeps it.
  run constantsTest = init.then(all {
    Set(1, 2, 3).forall(x => q::debug("constant", 1) + 1 == 2),
    Set(1, 2).map(x => Set(q::debug("in a call", 5)).size()) == Set(1),
    q::debug(q::debug("the text of a text", "text"), q::debug("value", q::debug("inner value", 1))) == 1,
    change(1, i::Idle),
  })

  run valuesOfMessagesTest = init.then(all {
    q::debug("set", Set(2, 1)) == Set(1, 2),
    q::debug("record", { b: 1, a: "s" }).b == 1,
    q::debug("list", [(1, true)]).length() == 1,
    q::debug("map", Map(1 -> "a")).keys() == Set(1),
    q::debug("variant", i::Pair((1, false))) != i::Idle,
    q::debug("plain variant", i::Idle) == i::Idle,
    q::debug("interval", 1.to(3)).contains(2),
    change(1, i::Idle),
  })

  // These end before the last element.
  run earlyTest = init.then(all {
    Set(1, 2, 3).exists(x => q::debug("early exists", x) == 1),
    not(Set(1, 2, 3).forall(x => q::debug("early forall", x) == 2)),
    change(1, i::Idle),
  })

  // The nondet takes the whole test back, so there is no state in the end.
  run takenBackTest = {
    nondet k = Set(1).oneOf()
    init.then(change(k, i::Idle)).then(all { q::debug("last", n) > 5, change(1, i::Idle) })
  }

  run failedTest = init.then(change(1, i::Idle)).expect(q::debug("expect", n) == 2)
  run assertTest = init.then(all { assert(q::debug("assert", n) == 1), change(1, i::Idle) })
}
