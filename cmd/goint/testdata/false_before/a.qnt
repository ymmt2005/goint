module core {
  const MAX: int
  var n: int
  action init = n' = 0

  //goint:mutant nothing changes
  //@breaks tiny
  //@- n + 1
  //@+ (n + 1)

  //goint:mutant nothing changes here either
  //@breaks c::small
  //@- n + 1
  //@+ (n + 1)
  action step = n' = if (n < MAX) n + 1 else n
  invariant small = n < 3
}

// Both tiny and c::small are false without a mutant.
module a {
  import core(MAX = 2).*
  val tiny = n < 1
}

module b {
  import core(MAX = 2).*
  import core(MAX = 5) as c
  action init2 = all { init, c::init }
  action step2 = all { step, c::step }
}
