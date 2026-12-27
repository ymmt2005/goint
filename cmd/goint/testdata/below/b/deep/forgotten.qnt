module forgotten {
  var b: bool
  action init = b' = true
  action step = b' = b
  observation yes = b
}
