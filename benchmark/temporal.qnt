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

// A small model and a property with N assumptions. It is a violation as long as N is smaller than Size. With as many as this, weak and strong are true.
module ring {
  const N: int
  const Size: int

  var x: int

  action init = x' = 0
  action move(i) = all { x == i, x' = (x + 1) % Size }
  action step = any { x' = (x + 1) % Size, x' = x }

  temporal goal = always(eventually(x == 0))
  temporal weak = 0.to(N - 1).forall(i => weakFair(move(i), x)) implies goal
  temporal strong = 0.to(N - 1).forall(i => strongFair(move(i), x)) implies goal
  temporal leads = 0.to(N - 1).forall(i => x == i leadsTo x == i + 1) implies goal
}

// N processes go round through M places. Each step from a place is an action of its own, and all of them are fair.
module grid {
  const N: int
  const M: int

  val Processes = 0.to(N - 1)
  val Places = 0.to(M - 1)

  var at: int -> int

  action init = at' = Processes.mapBy(p => 0)
  action move(p, m) = all { at.get(p) == m, at' = at.set(p, (m + 1) % M) }
  action step = { nondet p = Processes.oneOf() nondet m = Places.oneOf() move(p, m) }

  temporal fair = Processes.forall(p => Places.forall(m => weakFair(move(p, m), at)))
  temporal goesRound = fair implies Processes.forall(p => always(eventually(at.get(p) == 0)))
}

module lock6 { import lock(N = 6).* }
module lock8 { import lock(N = 8).* }
module lock10 { import lock(N = 10).* }
module lock12 { import lock(N = 12).* }
module lock14 { import lock(N = 14).* }
module crash4 { import crash(N = 4).* }
module crash8 { import crash(N = 8).* }
module crash12 { import crash(N = 12).* }
module crash300 { import crash(N = 300).* }
module ring5 { import ring(N = 5, Size = 100).* }
module ring6 { import ring(N = 6, Size = 100).* }
module ring16 { import ring(N = 16, Size = 100).* }
module ring17 { import ring(N = 17, Size = 100).* }
module ring22 { import ring(N = 22, Size = 100).* }
module ring24 { import ring(N = 24, Size = 100).* }
module ring38 { import ring(N = 38, Size = 100).* }
module ring1000 { import ring(N = 1000, Size = 1000).* }
module grid8 { import grid(N = 4, M = 8).* }
module grid16 { import grid(N = 4, M = 16).* }
module grid100 { import grid(N = 2, M = 100).* }
