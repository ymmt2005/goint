module counter_again {
  var n: int
  action init = n' = 0
  action step = all { n > -5, n' = 1 - n // again
  }
  invariant positive = n >= 0
}
