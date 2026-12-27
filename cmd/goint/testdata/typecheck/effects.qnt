module effects {
  var n: int
  action twoTimes = all { n' = 1, n' = 2 }
  val reads = n
  pure val pureReads = n
}
module also_wrong {
  var m: int
  action twoTimes = all { m' = 1, m' = 2 }
}
