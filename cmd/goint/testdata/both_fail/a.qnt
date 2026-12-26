module undefined {
  var n: int
  invariant divides = 6 / n > 0
}

// In the last state, low is false, and u::divides divides by zero.
module a {
  import undefined as u
  action init = u::n' = 1
  action step = u::n' = 0
  invariant low = u::n > 0
}
