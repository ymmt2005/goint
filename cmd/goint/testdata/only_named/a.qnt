// The specs before Quint 0.34 have no invariant.
module a {
  var n: int
  action init = n' = 0

  //goint:mutant one more
  //@breaks small
  //@- n < 2
  //@+ n < 3
  action step = n' = if (n < 2) n + 1 else n
  val small = n < 3
}

module aTest {
  import a.*
  run twice = init.then(step).then(step)
}

module limit {
  var m: int
  action init = m' = 0

  //goint:mutant one more m
  //@breaks l::few
  //@- m < 5
  //@+ m < 6
  action step = m' = if (m < 5) m + 1 else m
  invariant few = m < 6
}

// The mutant names the invariant with its prefix, so it is checked.
module user {
  import limit as l
  action init = l::init
  action step = l::step
}
