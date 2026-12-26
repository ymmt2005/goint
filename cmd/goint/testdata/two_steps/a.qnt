module a {
  var n: int
  action init = n' = 0
  action step = n' = if (n < 2) n + 1 else n
  action faulty = any { step, n' = n + 1 }
  invariant small = n < 3
}
