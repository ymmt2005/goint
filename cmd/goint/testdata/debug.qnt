// Messages of q::debug in a run and in tests.
module inner {
  const N: int
  var n: int
  run innerTest = n' = N
}
module instances {
  import inner(N = 1) as V
  import inner(N = 2) as W
}
module no_state {
  var n: int
  action init = n' = q::debug("before", 1) / 0
  action step = n' = n
}
module rare {
  var n: int
  action init = n' = 0
  action step = all { n < 5, n' = n + 1, if (n == 9) q::debug("never", n) > 0 else true }
  run quietTest = init.then(step)
}
module impossible {
  var n: int
  action init = all { q::debug("in init", 1) > 5, n' = 0 }
  action step = n' = n
}
module taken_back {
  var n: int
  action init = n' = q::debug("start", 0)
  run aTest = { nondet k = Set(1).oneOf() init.then(n' = q::debug("choice", k)).then(all { q::debug("last", n) > 5, n' = 9 }) }
}
module debug {
  var n: int
  action init = n' = q::debug("start", 0)
  action step = { nondet k = 1.to(1000).oneOf() all { n < 3000, n' = n + q::debug("choice", k) } }
  invariant small = q::debug("checked", n) < 1500
  invariant positive = q::debug("other", n) >= 0
  observation high = q::debug("seen", n) > 2500
  invariant mistaken = q::debug("divisor", n) < 1000 or 1 / 0 == 1

  run goodTest = init.then(step).then(step)
  run expectTest = init.expect(q::debug("in expect", n) == 0)
  run badTest = init.then(step).expect(q::debug("expected", n) > 1000)
}
