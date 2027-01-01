module a {
  const MAX: int
  var n: int
  action init = n' = 0

  //goint:mutant one more
  //@breaks small
  //@- n < MAX
  //@+ n <= MAX
  action step = n' = if (n < MAX) n + 1 else n
  invariant small = n < 3
}

module good { import a(MAX = 2).* }

// Only a variant keeps the first one, and nothing breaks the second one.
module high {
  import a(MAX = 5).*
  invariant kept = n >= 0
  invariant forgotten = n < 9
}
