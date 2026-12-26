module a {
  const MAX: int
  var n: int
  action init = n' = 0
  action step = n' = if (n < MAX) n + 1 else n
  invariant small = n < 3
}

module good { import a(MAX = 2).* }


module high {
  import a(MAX = 5).*
  observation five = n == 5
}
