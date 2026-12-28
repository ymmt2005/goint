// The models for the section "Temporal properties" in README.md.

// Processes wait for a lock. One gets it at a time.
module lock {
  const N: int
  pure val P = 0.to(N - 1)

  var waits: Set[int]
  var holder: int

  action init = all { waits' = Set(), holder' = -1 }
  action ask(p) = all { not(waits.contains(p)), holder != p, waits' = waits.union(Set(p)), holder' = holder }
  action enter(p) = all { holder == -1, waits.contains(p), waits' = waits.exclude(Set(p)), holder' = p }
  action leave(p) = all { holder == p, waits' = waits, holder' = -1 }
  action step = { nondet p = P.oneOf() any { ask(p), enter(p), leave(p) } }

  temporal fair = P.forall(p => strongFair(enter(p), (waits, holder)) and weakFair(leave(p), (waits, holder)))
  temporal served = fair implies P.forall(p => waits.contains(p) leadsTo holder == p)
}

// Processes pass a token around, until one of them crashes.
module crash {
  const N: int
  pure val P = 0.to(N - 1)

  var up: Set[int]
  var token: int

  action init = all { up' = P, token' = 0 }
  action crash = { nondet p = P.oneOf() all { up == P, up' = P.exclude(Set(p)), token' = token } }
  action pass(p) = all { token == p, up.contains(p), up' = up, token' = (p + 1) % N }
  action step = any { crash, { nondet p = P.oneOf() pass(p) } }

  // Only those that never crash are fair.
  temporal fair = P.forall(p => always(up.contains(p)) implies weakFair(pass(p), token))
  temporal goesOn = fair implies (always(eventually(token == 0)) or eventually(up != P))
}

// A small model and a property with N assumptions. Each is a violation, or true with 100 weakFair.
module ring {
  const N: int
  pure val Size = 100

  var x: int

  action init = x' = 0
  action move(i) = all { x == i, x' = (x + 1) % Size }
  action step = any { x' = (x + 1) % Size, x' = x }

  temporal goal = always(eventually(x == 0))
  temporal weak = 0.to(N - 1).forall(i => weakFair(move(i), x)) implies goal
  temporal strong = 0.to(N - 1).forall(i => strongFair(move(i), x)) implies goal
  temporal leads = 0.to(N - 1).forall(i => x == i leadsTo x == i + 1) implies goal
}

module lock6 { import lock(N = 6).* }
module lock8 { import lock(N = 8).* }
module lock10 { import lock(N = 10).* }
module lock12 { import lock(N = 12).* }
module lock14 { import lock(N = 14).* }
module crash4 { import crash(N = 4).* }
module crash8 { import crash(N = 8).* }
module crash12 { import crash(N = 12).* }
module ring5 { import ring(N = 5).* }
module ring6 { import ring(N = 6).* }
module ring16 { import ring(N = 16).* }
module ring17 { import ring(N = 17).* }
module ring22 { import ring(N = 22).* }
module ring24 { import ring(N = 24).* }
module ring38 { import ring(N = 38).* }
module ring39 { import ring(N = 39).* }
module ring62 { import ring(N = 62).* }
module ring63 { import ring(N = 63).* }
module ring100 { import ring(N = 100).* }
