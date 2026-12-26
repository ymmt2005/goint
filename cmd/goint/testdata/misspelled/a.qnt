module a {
  const MAX: int
  var n: int
  action init = n' = 0
  action step = n' = if (n < MAX) m + 1 else n
  invariant small = n < 3
}

module design { import a(MAX = 2).* }

module high { import a(MAX = 9).* }

// The invariant is false here, but it has a prefix.
module only_hidden {
  import a(MAX = 9) as b
  action init = b::init
  action step = b::step
  observation nine = b::n == 9
}

module both {
  import a(MAX = 2).*
  import a(MAX = 9) as b
  action init2 = all { init, b::init }
  action step2 = all { step, b::step }
}
