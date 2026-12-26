module a {
  var n: int
  action init = n' = 0
  action step = n' = if (n < 4) n + 1 else n
  invariant small = n < 3
  invariant positive = n >= 0
  invariant inverse = 12 / (n + 1) > 0
  observation nine = n == 9
}

module fine {
  import a.*
  action init2 = init
  invariant sane = n < 9
  observation four = n == 4
}

module endless {
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  invariant natural = n >= 0
}

module nothing {
  var n: int
  action init = n' = 0
  action step = n' = n
}

module stuck {
  var n: int
  action init = n' = 0
  action step = all { n > 0, n' = n }
  invariant zero = n == 0
  invariant forgotten = n < 1
}

module nobody {
  invariant lonely = 1 < 2
}

module unreached {
  var n: int
  action init = n' = 0
  action step = n' = n
  observation one = n == 1
}
