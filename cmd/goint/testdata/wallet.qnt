module wallet {
  type Entry = { who: str, amount: int }
  var balances: str -> int
  var log: List[Entry]

  action init = all { balances' = Map("ann" -> 5, "bob" -> 0), log' = [] }
  action move(from: str, into: str, amount: int): bool = all {
    from != into,
    balances.get(from) >= amount,
    balances' = balances.setBy(from, b => b - amount).setBy(into, b => b + amount),
    log' = log.append({ who: from, amount: amount }),
  }
  action step = {
    nondet from = balances.keys().oneOf()
    nondet into = balances.keys().oneOf()
    nondet amount = 1.to(5).oneOf()
    move(from, into, amount)
  }
  val total = balances.keys().fold(0, (sum, who) => sum + balances.get(who))

  run moveTest = init.then(move("ann", "bob", 2)).expect(balances == Map("ann" -> 3, "bob" -> 2))
  run totalTest = init.then(10.reps(_ => step)).then(all { assert(total == 5), step })
  run tooMuchTest = init.then(move("ann", "bob", 6).fail())
}

module broken {
  import wallet.*
  const LIMIT: int
  run annKeepsOneTest = init.then(4.reps(_ => step)).expect(balances.get("ann") > 0)
  run strangerTest = init.then(move("ann", "bob", 1)).then(move("ann", "eve", 1))
  run impossibleTest = init.then(move("bob", "ann", 1)).then(step)
  run spentTest = init.then(move("ann", "bob", 5)).expect(balances.get("ann") == 0).then(move("ann", "bob", 1)).then(step)
  run falseTest = init.then(all { total > 5, step })
  run limitTest = init.expect(total < LIMIT)
  run onlyTest(n) = init.expect(total < n)
  val sizeTest = 3
}

// Ways that fail in the middle leave their states behind, as in Quint.
module attempts {
  var x: int
  action init = x' = 0
  action inc = x' = x + 1
  action big = all { x > 100, inc }
  action both = inc.then(inc)
  run stuckTest = init.then(any { inc.then(big), both.then(big) }).then(inc)
  run divisionTest = init.then(any { big, both.then(big), x' = 1 / (x - x) })
  action add(n) = x' = x + n
  action using(op, n) = op(n)
  action local = { action twice(n) = add(2 * n) using(twice, 3) }
  run namesTest = init.then(using(add, 5)).then(local).expect(x < 5)
  run possibleTest = init.then(inc).then({ nondet n = 7.to(9).oneOf() x' = x + n }.fail())
  run valueTest = init.then(any { inc.then(big), inc.then(inc).then(big), both.then(both) }).then(inc).expect(x < 5)
}

// Tests with an operator that goint does not have, beside one that it can run.
module partly {
  var x: int
  action init = x' = 0
  run listsTest = init.expect(Set(x).allLists() == Set())
  run goodTest = init.expect(x == 0)
}

// Operators from definitions without parameters. The trace shows each call once.
module kept {
  var n: int
  action init = n' = 1
  action coin = { nondet x = 1.to(3).oneOf() x > 2 }
  action store = { val z = n k => n' = k + z }
  action checked = { val low = 1 store }
  action logged = { val low = 2 checked }
  action guarded = { val limit = 4 (a, b) => all { n < limit, a, b } }
  action step = guarded(coin, logged(1))
  val small = n < 2
  def top = { val z = n head }
  val mistake = top([]) == n
  run keptTest = init.then(logged(1)).expect(small)
}
// It has only pure definitions, so the actions set nothing.
module pure_only {
  pure def more(k) = k + 1
  action init = true
  action step = true
  invariant wrong = more(3) == 5
}

// The set is fine as a value, but too large for a state.
module too_large {
  var s: Set[int]
  action init = s' = Set()
  action grow(k) = s' = 1.to(k)
  action step = { nondet k = Set(3, 100000000).oneOf() all { k > 3, grow(k) } }
  invariant fine = true
}
