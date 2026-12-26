module ordered {
  import bank(START = 5).*
  invariant own = log.length() < 9
}

module bank {
  const START: int
  type Account = Closed | Open({ owner: str, balance: int })
  var accounts: str -> Account
  var seen: Set[int]
  var log: List[int]
  var last: (str, int)

  pure def share(total: int, people: int): int = total / people

  action init = all {
    accounts' = Map("a" -> Open({ owner: "ann", balance: START }), "b" -> Closed),
    seen' = Set(0, 1),
    log' = [],
    last' = ("", 0),
  }
  action pay(id: str, amount: int): bool = match accounts.get(id) {
    | Open(a) => all {
        a.balance >= amount,
        accounts' = accounts.set(id, Open({ ...a, balance: a.balance - amount })),
        seen' = seen.exclude(Set(0)).union(Set(amount)),
        log' = log.append(amount),
        last' = (id, amount),
      }
    | Closed => all { false, accounts' = accounts, seen' = seen, log' = log, last' = last }
  }
  action step = {
    nondet id = accounts.keys().oneOf()
    nondet amount = Set(2, 3).oneOf()
    pay(id, amount)
  }
  action stuck = all { START < 0, pay("a", 1) }

  invariant short = log.length() < 2
  invariant rich = accounts.get("a") != Closed implies log.length() < 2
  invariant fair = share(6, 2 - log.length()) > 0
  val known = accounts.get("c") == Closed
  observation paid = log.length() == 1
  observation never = log.length() == 9
}

module small { import bank(START = 5).* }

module apart {
  import bank(START = 5) as b
  var accounts: int
  action init = all { b::init, accounts' = 0 }
  action step = all { b::step, accounts' = accounts + 1 }
  invariant many = accounts < 9
}

module layer { import bank(START = 5).* }

/// layer does not export the invariants of bank.
module on_a_layer {
  import layer.*
  var n: int
  action init = n' = 0
  action step = n' = 0
  invariant zero = n == 0
}

module both_ways {
  import on_a_layer.*
  import on_a_layer as o
}

module nothing_to_check {
  import bank(START = 5) as b
  action init = b::init
  action step = b::step
}

module inline {
  var n: int
  action init = n' = 0
  action step = {
    nondet by = Set(1, 2).oneOf()
    n' = 6 / (by - 2)
  }
}

module part {
  const LIMIT: int
  var x: int
  action partInit = x' = 0
  action partStep = x' = if (x < 5) x + 1 else x
  invariant below = x < LIMIT
  invariant sane = 1 < 2
}

module wrapper {
  import part(LIMIT = 3) as b
  action wrapperInit = b::partInit
  action wrapperStep = b::partStep
}

// One of the two copies of part has no name here, and its invariant is false.
module two_copies {
  import part(LIMIT = 9).*
  import wrapper.*
  action init = all { partInit, wrapperInit }
  action step = all { partStep, wrapperStep }
}

module inline_start {
  var n: int
  action init = {
    nondet by = Set(2).oneOf()
    n' = 6 / (by - 2)
  }
  action step = n' = n
}

module endless {
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  invariant natural = n >= 0
}

module passes_on {
  export endless.*
}

// The export brings the module here, but not its invariant.
module takes_two {
  import passes_on.init
  import passes_on.step
  invariant fine = true
}

module node {
  const SIZE: int
  import part(LIMIT = SIZE) as l
  action nodeInit = l::partInit
  action nodeStep = l::partStep
}

// The two copies of part have different names in the warning.
module two_nodes {
  import node(SIZE = 9) as p
  import node(SIZE = 3) as q
  action init = all { p::nodeInit, q::nodeInit }
  action step = all { p::nodeStep, q::nodeStep }
  invariant fine = true
}
