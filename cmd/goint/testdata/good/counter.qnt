module core {
  import rules(LIMIT = MAX).* from "./rules"
  const MAX: int
  var n: int
  var last: int
  action start = all { n' = 0, last' = 0 }
  action move = any {
    //goint:mutant it goes too far
    //@breaks small, near
    //@- mayAdd(n), n' = n + 1
    //@+ n < 9, n' = n + 2
    all { mayAdd(n), n' = n + 1, last' = n },
    all { n > 0, n' = n - 1, last' = n },
  }
  invariant small = n <= 3
  invariant near = n - last <= 1 and last - n <= 1
}

module counter {
  import core(MAX = 3).*
  observation full = n == 3
}

/// The limit is too high.
module counter_high {
  import core(MAX = 5).*
}

module only_possible {
  var n: int
  action init = n' = 0
  action step = n' = 1 - n
  observation one = n == 1
}
