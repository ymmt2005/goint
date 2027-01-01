module design {
  var n: int
  action init = n' = 0
  action step = all { n < 3, n' = n + 1 }
  invariant small = n < 2
}
module runs {
  import design as d
  action historyInit = d::init
  action historyStep = d::step
}
