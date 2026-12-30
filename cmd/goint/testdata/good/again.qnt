module counter_again {
  var n: int
  action init = n' = 0

  //goint:mutant it goes below zero
  //@breaks positive
  //@- n' = 1 - n
  //@+ n' = n - 1
  action step = all { n > -5, n' = 1 - n // again
  }
  invariant positive = n >= 0
}
