module m {
  import part.* from "../b/part"
  var n: int
  action init = n' = 0
  action step = n' = after(n)
  observation two = n == 2
}
