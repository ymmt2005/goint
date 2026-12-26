module a {
  const MAX: int
  var n: int
  action init = n' = 0
  action step = n' = if (n < MAX) n + 1 else n
  invariant small = n < 3
}

module design {
  import a(MAX = 2).*
  export a.*
}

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

// The model design checks the invariant of the same copy, but a step here could do more.
module coverage {
  import design as d
  var steps: int
  action init = all { d::init, steps' = 0 }
  action step = all { steps < 4, d::step, steps' = steps + 1 }
  observation late = steps == 4
}

// The step can do more than the one of design, so d::small is false here.
module crash {
  import design as d
  action init = d::init
  action step = any { d::step, d::n' = 7 }
  observation broken = d::n == 7
}

// The invariant cannot be evaluated in each state, which changes nothing here.
module partial {
  import undefined as u
  action init = u::n' = 1
  action step = u::n' = 0
  observation end = u::n == 0
}

module undefined {
  var n: int
  invariant divides = 6 / n > 0
}

// The import takes the actions only, so no name here stands for the invariant.
module only_actions {
  import design.init
  import design.step
  invariant fine = true
}
