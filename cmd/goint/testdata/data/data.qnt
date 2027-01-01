module numbers {
  pure val cases = 1.to(3).map(n => { n: n, square: n * n })
}

module counter {
  var n: int
  action historyInit = n' = 0
  action historyStep = all { n < 3, n' = n + 1 }
  invariant small = n < 4
}

module too_far {
  import counter.*
  invariant smaller = n < 2
}

module divides {
  import counter.*
  invariant positive = 6 / (2 - n) > 0
}

module divides_cases {
  pure val cases = 0.to(3).map(n => 6 / n)
}

module empty {
  pure val cases = Set()
}
