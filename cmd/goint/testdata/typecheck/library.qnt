// A library has no init, and its constants have no values.
module library {
  const N: int
  assume positive = N > 0
  var n: int
  pure def twice(x) = 2 * x
  action add(k) = n' = n + twice(k) + N
  temporal grows = always(n > 0)
  // No other command can run these, but their types are right.
  val lists = allLists(Set(1))
  val mistake = 1 / 0
}
