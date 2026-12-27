module core {
  const MAX: int
  var n: int
  action init = n' = 0
  action step = n' = if (n < MAX) n + 1 else n
  invariant small = n < 3
}

module one {
  import core(MAX = 2).*
  export core.*
}

module two { import core(MAX = 3).* }

module lost {
  import core(MAX = 7).*
  export core.*
}

// The testdata has this one, which checks no model.
module data { import core(MAX = 8).* }

// This one has nothing to check, and the next one no step.
module nothing {
  var n: int
  action init = n' = 0
  action step = n' = n
}

module no_step {
  import core(MAX = 1) as c
  observation zero = c::n == 0
}

// Nothing is lost here: it imports a model that the list has.
module oneTest {
  import one.*
  run twice = init.then(step).then(step)
}

// This one does not make up for the module that it imports.
module lostTest {
  import lost as l
  run twice = l::init.then(l::step)
}

// Not lost: there is no step.
module no_step_here {
  import core(MAX = 4) as c
  action init = c::init
  observation zero = c::n == 0
}

// Lost: it is the listed model with something more to check.
module more {
  import one.*
  observation end = n == 2
}
