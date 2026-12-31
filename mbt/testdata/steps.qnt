/// A counter without a variable kind, for tests of the steps and of the limit.
module steps {
  var n: int

  //goint:mutant it counts too far
  //@breaks small
  //@- n + by <= 9
  //@+ n + by <= 10
  action add(by) = all { n + by <= 9, n' = n + by }

  action historyInit = n' = 0

  action historyStep = any {
    { nondet by = Set(1, 2).oneOf() add(by) },
    all { n > 0, n' = 0 },
  }

  invariant small = n <= 9
}
