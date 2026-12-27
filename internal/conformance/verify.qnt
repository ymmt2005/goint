/// The specs for the calls of quint verify in verify.go. Most of them count to 3, where the invariant small is false.
/// So the result of a call tells which invariants it checked.

/// Without --main, the module with the name of the file counts.
module verify {
  import counter.*
  import counter as c
}

module counter {
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
  action toTwo = all { n < 2, n' = n + 1 }
  action never = all { n > 5, n' = n }
  action stay = n' = n
  action from(i) = n' = i
  invariant small = n < 3
  invariant positive = n >= 0
  val even = n % 2 == 0
  temporal always_small = always(n < 3)
  observation two = n == 2
  observation nine = n == 9
}

/// It has no invariant.
module plain {
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
}

module base {
  const N: int
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
  invariant below = n < N
  observation atN = n == N
}

/// The invariants of base are its own.
module instance { import base(N = 2).* }

/// Nobody checks b::below.
module prefixed {
  import base(N = 2) as b
  action init = b::init
  action step = b::step
}

/// Only one of the two instances starts, and its invariant is true.
module two_instances {
  import base(N = 9).*
  import base(N = 2) as b
}

module member {
  import counter.small
  import counter as c
  action init = c::init
  action step = c::step
}

module middle {
  import counter.*
  export counter.*
}

/// What middle exports is here, too.
module exported { import middle.* }

module quiet {
  import counter.*
  action start = n' = 0
  action count = all { n < 3, n' = n + 1 }
}

/// quiet does not export the invariants.
module hidden {
  import quiet.*
  action init = start
  action step = count
}

/// A division by zero, after the invariant is false or before it.
module mistake {
  var n: int
  action init = n' = 3
  action step = n' = n - 1
  invariant above = n > 1
  invariant divides = 6 / n > 0
}

/// The mistake is in an observation, which Quint evaluates only if it has to look for it.
module mistaken_observation {
  import plain.*
  observation divides = 6 / (n - 1) > 0
}

/// The usual way to go around a ring. The left side of % is negative once.
module ring {
  var at: int
  action init = at' = 2
  action step = at' = (at - 1) % 5
  invariant inRing = at.in(0.to(4))
}

/// A key that is not there does not matter to TLC once it knows the answer.
module lazy {
  var votes: int -> bool
  action init = votes' = Map(1 -> true)
  action step = votes' = votes
  invariant someYes = Set(1, 2).exists(n => votes.get(n))
}

/// Numbers that need more than 32 bits.
module large {
  var n: int
  action init = n' = 1
  action step = all { n < 10000000000, n' = n * 10 }
  invariant positive = n > 0
}

module bounded {
  const N: int
  assume enough = N > 0
  var n: int
  action init = n' = N
  action step = n' = n
  invariant same = n == N
}

/// The assumption of bounded is false here.
module unbounded { import bounded(N = -1).* }

module cell {
  var x: int
  action reset = x' = 0
  action startAt(n) = x' = n
  action keep = x' = x
}

module proto {
  const N: int
  import cell.*
  action begin = startAt(N)
  action stay = keep
  val value = x
}

/// proto does not export x, so there are two of them, and x is that of cell.
module leak {
  import cell.*
  import proto(N = 5).*
  action init = all { reset, begin }
  action step = all { keep, stay }
  invariant apart = x == 0 and value == 5
}

module exporter {
  import bounded(N = 7) as m
  export m
}

module exported_instance {
  import exporter.*
  action init = m::init
  action step = m::step
  invariant seven = m::n == 7
}

module workers {
  const N: int
  var n: int
  action init = all { N > 3, n' = N }
  action step = n' = n
  invariant enough = n > 3
}

/// No state is possible at the start, since N is too small.
module no_initial_state { import workers(N = 2).* }

/// Which client is the first one depends on the order in which fold goes through the set.
module first_in_line {
  pure val clients = Set("zoe", "eve", "bob")
  var queue: List[str]
  action init = queue' = clients.fold([], (acc, c) => acc.append(c))
  action step = queue' = queue
  invariant bobIsFirst = queue.head() == "bob"
}

/// For quint run. A sample finds the rare things in a few of many ways.
module random {
  var n: int
  action init = n' = 0
  action step = any {
    { nondet i = 1.to(3).oneOf() all { n + i < 30, n' = n + i } },
    all { n > 5, n' = 0 },
  }
  action mayFail = { nondet i = 1.to(200).oneOf() all { i > 100, n' = i - 100 } }
  invariant notSeven = n != 7
  val below = n < 200
  val high = n > 20
}

/// The observation divides by zero in the state after the one in which it is true.
module mistake_after_reached {
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  invariant positive = n >= 0
  observation one = 1 / (2 - n) == 1
}

/// The step does not set m. quint run accepts that if nothing reads m.
module forgets {
  var n: int
  var m: int
  action init = all { n' = 0, m' = 0 }
  action step = n' = n + 1
  invariant positive = n >= 0
  val known = Set(1, 2).exists(k => k == 1 or m == 5)
}

/// Samples that go through 1 have reached the observation when they come to 2, where it divides by zero. The others have not.
module mistake_on_one_way {
  var n: int
  action init = n' = 0
  action step = any { n' = n + 1, all { n == 0, n' = 2 } }
  invariant positive = n >= 0
  observation one = 1 / (2 - n) == 1
}

/// m gets its first value after the initial state.
module sets_later {
  var n: int
  var m: int
  action init = n' = 0
  action step = all { n' = n + 1, m' = n + 5 }
  invariant early = n < 1 or m != 5
}

/// Only one of 216000 ways is possible in each step.
module many_ways {
  var n: int
  val cells = tuples(1.to(60), 1.to(60), 1.to(60))
  action init = n' = 1
  action step = { nondet c = cells.oneOf() all { c._1 == n, c._2 == n, c._3 == n, n' = n + 1 } }
  invariant small = n < 4
}

module endless {
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  invariant positive = n >= 0
  run longTest = 1000000000.reps(i => n' = i).expect(n < 0)
  run manyTest = any { n' = 1, n' = 2 }
}

// The element that chooseSome gives is not free: these have one order in TLC and in goint.
module choose {
  var n: int
  var s: Set[int]
  action init = all { n' = Set(3, 1, 2).chooseSome(), s' = Set(5, 7) }
  action step = all { s != Set(), n' = s.chooseSome(), s' = s.exclude(Set(s.chooseSome())) }
  invariant order = Set((1, Set(5, 7)), (5, Set(7)), (7, Set())).contains((n, s))
  invariant known = Set(1, 5, 7).contains(n)
  invariant other = Set(4, 9).filter(x => x > n).fold(0, (a, b) => a + b) == 0 or Set(4, 9).filter(x => x > n).chooseSome() > n
  observation last = s == Set()
}

module choose_nothing {
  var n: int
  action init = n' = 0
  action step = n' = Set(1, 2).filter(x => x > 5).chooseSome()
  invariant any_value = n < 9
}

// The initial action reads a variable, which has no value there, but only for one choice. The step reads it, too, so an evaluator that keeps the value could take it for the next sample.
module reads_too_early {
  var n: int
  val last = n
  action init = { nondet k = 1.to(9).oneOf() if (k > 8) n' = last + 1 else n' = k }
  action step = all { last > 100, n' = n }
  invariant below = last < 100
}
