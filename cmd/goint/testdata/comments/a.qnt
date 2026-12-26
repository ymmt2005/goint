module a {
  var n: int
  action init = n' = 0
  action step = all {
    n >= 0, n < 3,
    n' = n + 1,
  }
  invariant small = n <= 3
}
