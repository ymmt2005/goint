/// Small modules with typical problems, for the page about them.
module stuck {
  var n: int
  action init = n' = 0
  action step = all { n > 3, n' = n + 1 }
  invariant small = n < 5
  observation moved = n > 0
}

module debugging {
  var n: int
  action init = n' = 0
  action step = n' = q::debug("next", n + 1)
  invariant small = n < 3
}

module design {
  var n: int
  action init = n' = 0
  action step = n' = 1 - n
  invariant small = n < 2
}

module hidden {
  import design as d
  action init = d::init
  action step = d::step
  invariant positive = d::n >= 0
}

module nothing {
  var n: int
  action init = n' = 0
  action step = n' = n
}

module missing {
  var stock: str -> int
  action init = stock' = Map("pen" -> 2)
  action step = stock' = stock
  invariant enough = stock.get("ink") >= 0
}

module large {
  var n: int
  action init = n' = 0
  action step = n' = 1 - n
  invariant small = n < 2
  temporal steady = 0.to(2000).forall(i => always(n <= 1 + i))
}
