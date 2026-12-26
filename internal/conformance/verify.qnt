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
