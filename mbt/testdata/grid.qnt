// A model with 90,601 states, for tests of the limits.
module grid {
  var a: int
  var b: int
  action right = all { a < 300, a' = a + 1, b' = b }
  action up = all { b < 300, a' = a, b' = b + 1 }
  action historyInit = all { a' = 0, b' = 0 }
  action historyStep = any { right, up }
}
