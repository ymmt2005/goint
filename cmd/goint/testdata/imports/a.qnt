// A model that others also import for its type and its helper.
module queue {
  type Item = Small | Big
  pure def weight(i) = match i {
    | Small => 1
    | Big => 2
  }
  var items: List[Item]
  action init = items' = []
  action step = all { items.length() < 2, nondet i = Set(Small, Big).oneOf() items' = items.append(i) }
  invariant few = items.length() < 3
}

// It has no items, so qu::few says nothing about it.
module sender {
  import queue as qu
  var last: qu::Item
  action init = last' = qu::Small
  action step = last' = qu::Big
  invariant light = qu::weight(last) < 3
}

module core {
  const N: int
  assume positive = N > 0
  var n: int
  action init = n' = 0
  action step = n' = if (n < N) n + 1 else n
  invariant small = n <= 2
}

// The assumption is false here, but nothing uses this copy.
module helper {
  import core(N = 0) as c
  var x: int
  action init = x' = 1
  action step = x' = if (x < 4) x + 1 else x
  invariant low = x < 5
}

// There is no N at all, and the helper needs none.
module no_value {
  import sized as s
  var x: int
  action init = x' = 1
  action step = x' = if (x < 4) s::double(x) else x
  invariant low = x < 5
}

module sized {
  const N: int
  pure def double(i) = 2 * i
  var n: int
  invariant below = n < N
}

module core2 { import core(N = 2).* }

module core3 { import core(N = 3).* }

// Evaluating l::divides is a mistake in one state, and l::under is false in another. Nobody evaluates them.
module part {
  var n: int
  invariant divides = 6 / n != 7
  invariant under = n < 2
}

module both {
  import part as l
  action init = l::n' = 3
  action step = any { l::n' = 1, l::n' = 0, l::n' = 2 }
  observation one = l::n == 1
}

// It breaks two invariants in the same step, and goint names both.
module two_false {
  import part as l
  action init = l::n' = 3
  action step = any { l::n' = 1, l::n' = 0, l::n' = 2 }
  invariant not_one = l::n != 1
  invariant not_two = l::n != 2
}

// mid hides a copy whose name would be mid::c::small, which stands for another copy in alias.
module mid {
  import core(N = 3) as c
  action i = c::init
  action s = c::step
}

module other {
  import core(N = 1) as c
  export c
}

module alias {
  import mid.*
  import other as mid
  action init = all { i, mid::c::init }
  action step = all { s, mid::c::step }
  invariant fine = true
}
