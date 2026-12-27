module deep {
  var b: bool
  action init = b' = true
  action step = b' = not(b)
  observation no = not(b)
}
