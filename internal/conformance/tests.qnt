// These are cases for goint test. Package main compares it with quint test.
//
// go run ./internal/conformance/gen records the results of both evaluators. A test with random choices must pass or fail for nearly all of
// them, since goint makes others than Quint.
module lib {
  var z: int
  run libTest = (z' = 1).then(all { assert(z == 1), z' = z })
  run paramTest(k) = z' = k
}
module tests {
  import lib.*
  import lib as q
  var n: int
  var m: int
  action init = all { n' = 0, m' = 0 }
  action inc = all { n' = n + 1, m' = m }
  run okTest = init.then(inc).then(all { assert(n == 1), n' = n, m' = m })
  run falseTest = false
  run guardTest = init.then(all { n > 0, inc }).then(inc)
  run lastFalseTest = init.then(all { n > 0, inc })
  run failTest = init.then(all { n > 0, inc }.fail())
  run fail2Test = init.then(inc.fail())
  run fail3Test = init.then(all { n > 0, inc }.fail()).then(inc)
  run expectTest = init.then(inc).expect(n == 1)
  run expect2Test = init.then(inc).expect(n == 2)
  run expect3Test = init.expect(n == 0).then(inc).expect(n == 1).then(inc).expect(n == 2)
  run expect4Test = init.then(inc.expect(n == 1)).then(all { assert(n == 1), inc })
  run repsTest = init.then(3.reps(_ => inc)).then(all { assert(n == 3), n' = n, m' = m })
  run repsZeroTest = init.then(0.reps(_ => inc)).then(all { assert(n == 0), n' = n, m' = m })
  // The part before is false, or one of the repetitions.
  run repsFalseTest = init.then(3.reps(i => all { i < 1, inc }))
  run repsLastFalseTest = init.then(3.reps(i => all { i < 2, inc }))
  run expectFalseTest = init.then(all { n > 5, inc }).expect(n == 1)
  run expectOnlyFalseTest = all { false, init }.expect(true)
  run repsIndexTest = init.then(3.reps(i => all { assert(n == i), inc }))
  run laterUseTest = { val a = n init.then(inc).then(all { assert(a == 1), n' = n, m' = m }) }
  run placeValueTest = init.then({ val old = n inc.then(all { assert(old == 0), inc }) })
  run local2Test = init.then({ val a = n + 0 all { a == 0, inc }.then(all { assert(a == 0), assert(n == 1), n' = n, m' = m }) })
  run bigTest = { nondet x = 1.to(1000).oneOf() all { x == 5, init } }
  run smallTest = { nondet x = 1.to(99).oneOf() all { x == 5, init } }
  run pairTest = { nondet x = tuples(1.to(50), 1.to(50)).oneOf() all { x == (5, 7), init } }
  run emptyTest = { nondet x = Set().oneOf() init }
  run intTest = { nondet x = Int.oneOf() all { n' = x, m' = 0 } }
  run natTest = { nondet x = Nat.oneOf() all { n' = x, m' = 0 } }
  run powTest = { nondet x = 1.to(200).powerset().oneOf() all { n' = x.size(), m' = 0 } }
  run mapTest = { nondet x = 1.to(3).setOfMaps(1.to(3)).oneOf() all { x.get(1) == 3, x.get(3) == 2, init } }
  run infMapTest = { nondet x = 1.to(3).setOfMaps(Int).oneOf() all { n' = x.get(1), m' = 0 } }
  run nestTest = { nondet x = tuples(tuples(1.to(2), 1.to(2)), 1.to(2)).oneOf() all { n' = x._2, m' = 0 } }
  run anyTest = init.then(any { all { n > 0, inc }, all { n == 0, inc } }).expect(n == 1)
  run anyNoneTest = init.then(any { all { n > 0, inc }, all { n > 1, inc } }).then(inc)
  // A way that fails after then leaves its state behind, so the other one can start with n == 1.
  run anyLeavesTest = init.then(any { inc.then(all { n > 5, inc }), all { n' = n + 10, m' = m } }).expect(n == 10)
  run anyLeavesOrNotTest = init.then(any { inc.then(all { n > 5, inc }), all { n' = n + 10, m' = m } }).expect(n == 10 or n == 11)
  run notSetTest = inc
  run condTest = init.then(if (n > 0) inc else all { n' = 7, m' = m }).expect(n == 7)
  run twiceTest = all { n' = 1, m' = 0, assert(true) }.then(inc).expect(n == 2)
  run reachTest = init.then(3.reps(_ => any { inc, all { n' = n, m' = m + 1 } })).expect(n < 3)
  action actionTest = init
  val valTest = 1 + 1 == 2
  pure def defTest = 3
  val stateTest = n == 0
  temporal tempTest = always(n >= 0)

  // A choice from a set tries all elements only if there are not too many. For that, it matters how the set is made.
  val pairs = tuples(1.to(50), 1.to(50))
  var kept: Set[(int, int)]
  run constantPairsTest = { nondet x = pairs.oneOf() x == (5, 7) }
  run localPairsTest = { val q = pairs nondet x = q.oneOf() x == (5, 7) }
  run statePairsTest = (kept' = pairs).then({ nondet x = kept.oneOf() all { x == (5, 7), kept' = kept } })
  run listedPairsTest = { nondet x = pairs.filter(p => p._1 > 0).oneOf() x == (5, 7) }
  run setInSetTest = { nondet s = Set(pairs).oneOf() { nondet x = s.oneOf() x == (5, 7) } }
  run setInRecordTest = { nondet x = { a: pairs }.a.oneOf() x == (5, 7) }

  // An any does not try its parts again if something after it is false.
  run noWayBackTest = all { any { n' = 1, n' = 2 }, m' = 0 }.expect(n == 1)
  run laterFalseTest = { nondet x = Set(1, 2).oneOf() nondet y = 1.to(200).oneOf() all { x == 1, y > 0, init } }
  run callsTest = { action both(a, b) = all { n' = a, m' = b } both(3, 4) }.expect(n == 3 and m == 4)
  run passedTest = { action twice(a) = a.then(a) init.then(twice(inc)) }.expect(n == 2)
  run namedTest = init.then(2.reps(incBy)).expect(n == 3)
  action incBy(i) = all { n' = n + i + 1, m' = m }
  run localActionTest = { action go = inc init.then(go).then(go) }.expect(n == 2)
  run anyRestoresTest = init.then(any { all { n' = 9, m' = 9, n > 0 }, all { n' = 1, m' = 5 } }).expect(n == 1 and m == 5)
  run allRestoresTest = init.then(any { all { inc, n > 0 }, all { n' = 8, m' = m } }).expect(n == 8)
  run anyAfterFailTest = init.then(any { inc.fail(), inc }).expect(n == 1)
  run allLeavesNothingTest = init.then(all { inc, n > 0 }.fail()).then(inc)
  run nondetLeavesNothingTest = init.then({ nondet x = Set(1, 2).oneOf() all { x > 0, inc }.fail() })
  run matchTest = match Some(3) { | Some(x) => all { n' = x, m' = 0 } | None => init }
  // A condition with a random choice is an action. The body of same is always possible if c has one value for both uses. In goint, each use makes a choice.
  action same(c) = any { all { c, init }, all { c.fail(), init } }
  action coin(k) = { nondet x = 1.to(200).oneOf() x > k }
  action fair = coin(100)
  action heavyCoin(k) = { nondet x = 1.to(200).oneOf() 1.to(3).forall(i => 1.to(3).forall(j => i * j < 10 and x > k)) }
  action other = same
  action sameOf(f) = any { all { f(100), init }, all { f(100).fail(), init } }
  action otherOf = sameOf
  run argumentCoinTest = init.then(same(coin(100)))
  run argumentActionCoinTest = init.then(same(fair))
  run argumentLocalCoinTest = init.then({ action c = coin(100) same(c) })
  run argumentOfOtherTest = init.then(other(fair))
  run lambdaCoinTest = { action use(f) = same(f(100)) init.then(use(k => coin(k))) }
  run coinTest = init.then(any { all { fair, init }, all { fair.fail(), init } })
  run callCoinTest = init.then(any { all { coin(100), init }, all { coin(100).fail(), init } })
  run heavyCoinTest = init.then(any { all { heavyCoin(100), init }, all { heavyCoin(100).fail(), init } })
  run localCoinTest = init.then({ action c = coin(100) any { all { c, init }, all { c.fail(), init } } })
  run operatorCoinTest = init.then(sameOf(coin))
  run operatorOfOtherTest = init.then(otherOf(coin))
  run localRunCoinTest = init.then({ run c = coin(100) any { all { c, init }, all { c.fail(), init } } })
  // Quint runs go only once. For a local action, only its evaluator in Rust does that.
  run localRunTest = { run go = inc init.then(go).then(go) }.expect(n == 2)

  type Maybe = Some(int) | None
  run cachedTest = init.then(inc).then(all { double == 2, inc }).then(all { double == 4, inc })
  val double = 2 * n
}

/// Its constant has no value, so the tests that need it cannot run.
module unset {
  const N: int
  run needsTest = N > 0
  run otherTest = true
}
/// The same with assumptions about the constants, which nothing can check yet.
module unsetLimits {
  const N: int
  const Q: int
  pure val double = 2 * Q
  assume majority = double > N
  assume again = double > 0
  assume other = 1 < 2
  run plainTest = assert(1 + 1 == 2)
  run needsDoubleTest = assert(double > 0)
}

/// These sets are so large that a few samples must do.
module many {
  var n: int
  action init = n' = 0
  // Only the number of values of each part counts, and not that of the elements.
  run manyTuplesTest = { nondet x = tuples(1.to(50), 1.to(50), 1.to(50)).oneOf() all { x == (5, 6, 7), init } }
  run manyMapsTest = { nondet x = 1.to(17).setOfMaps(Bool).oneOf() all { 1.to(17).forall(i => x.get(i)), init } }
  run manyMapsFailTest = init.then({ nondet x = 1.to(17).setOfMaps(Bool).oneOf() all { 1.to(17).forall(i => x.get(i)), init } }.fail())
}

/// The parts of an element come from sets of maps, of tuples or of sets. All elements are tried if each part has fewer than 100 possible values.
module nested {
  var n: int
  action init = n' = 0
  run mapToPairsTest = { nondet m = Set(1).setOfMaps(tuples(1.to(20), 1.to(20))).oneOf() all { m.get(1) == (3, 4), init } }
  run mapToFewPairsTest = { nondet m = Set(1).setOfMaps(tuples(1.to(9), 1.to(9))).oneOf() all { m.get(1) == (3, 4), init } }
  run mapToMapsTest = { nondet m = 1.to(2).setOfMaps(1.to(5).setOfMaps(1.to(3))).oneOf() all { m.get(1).get(1) == 2, m.get(2).get(2) == 2, m.get(1).get(3) == 1, m.get(2).get(3) == 1, init } }
  run mapToFewMapsTest = { nondet m = 1.to(2).setOfMaps(1.to(4).setOfMaps(1.to(3))).oneOf() all { m.get(1).get(1) == 2, m.get(2).get(2) == 2, m.get(1).get(3) == 1, m.get(2).get(3) == 1, init } }
  run mapToSetsTest = { nondet m = 1.to(2).setOfMaps(1.to(7).powerset()).oneOf() all { m.get(1) == Set(1), m.get(2) == Set(3), init } }
  run mapToFewSetsTest = { nondet m = 1.to(2).setOfMaps(1.to(6).powerset()).oneOf() all { m.get(1) == Set(1), m.get(2) == Set(3), init } }
  run mapToListedTest = { nondet m = Set(1).setOfMaps(tuples(1.to(20), 1.to(20)).filter(p => p._1 > 0)).oneOf() all { m.get(1) == (3, 4), init } }
  run setsOfPairsTest = { nondet s = tuples(1.to(3), 1.to(3)).powerset().oneOf() all { s == Set((1, 2)), init } }
  run setsOfFewPairsTest = { nondet s = tuples(1.to(2), 1.to(3)).powerset().oneOf() all { s == Set((1, 2)), init } }
  run pairOfMapsTest = { nondet p = tuples(1.to(5).setOfMaps(1.to(3)), 1.to(2)).oneOf() all { p._1.get(1) == 2, p._1.get(2) == 2, p._1.get(3) == 1, p._1.get(4) == 1, init } }
  run pairOfSetsTest = { nondet p = tuples(1.to(7).powerset(), 1.to(2)).oneOf() all { p._1 == Set(1), init } }
  run pairOfFewSetsTest = { nondet p = tuples(1.to(6).powerset(), 1.to(2)).oneOf() all { p._1 == Set(1), init } }
  run pairOfPairsTest = { nondet p = tuples(tuples(1.to(20), 1.to(20)), 1.to(2)).oneOf() all { p._1 == (3, 4), init } }
  // A set of maps without keys has one element, and a choice from it needs no number.
  run emptyMapTest = { nondet p = tuples(Set().setOfMaps(1.to(5)), 1.to(20)).oneOf() all { p._2 == 20, init } }
  run emptyLargeMapTest = { nondet p = tuples(Set().setOfMaps(1.to(200)), 1.to(20)).oneOf() all { p._2 == 20, init } }
}

// Parameters that stand for a variable to assign to.
module targets {
  var n: int
  var m: int
  action init = all { n' = 1, m' = 1 }
  action change(v, e) = v' = e
  action inside(v, e) = { action go(k) = { action it = change(v, k) it } go(e) }
  run targetTest = init.then(all { change(n, 5), change(m, n) }).expect(n == 5 and m == 1)
  run targetInsideTest = init.then(all { inside(m, 6), change(n, m) }).expect(n == 1 and m == 6)
  def second(a, b) = b
  action kept = { val z = n (v, e) => v' = e + z }
  // Parameters and definitions with the same names, and other meanings.
  action callWith(f, v) = f(v)
  action both(f, v) = all { f(v), callWith(u => u' = 5, m) }
  action around(f, v) = { action go(x) = x > 0 all { go(v), f(v) } }
  run targetNamesTest = init.then(all { both(k => k > 0, n), n' = n }).expect(n == 1 and m == 5)
  run targetLocalNamesTest = init.then({ action go(x) = x' = 7 all { around(k => go(k), n), m' = m } }).expect(n == 7)
  run targetKeptTest = init.then(all { kept(n, 5), kept(m, n) }).expect(n == 6 and m == 2)
}

// Operators from definitions without parameters, in more than one state.
module later {
  var n: int
  action init = n' = 1
  action step = n' = n + 1
  def second(a, b) = b
  def ofValue = { val z = n (k) => k + z }
  def ofState = k => k + n
  def ofOperator = { def z(i) = n + i k => k + z(0) }
  def ofLambda = k => { val z = n k + z }
  run laterValueTest = init.expect(ofValue(5) == 6).then(step).expect(ofValue(5) == 7)
  run laterStateTest = init.expect(ofState(5) == 6).then(step).expect(ofState(5) == 7)
  run laterOperatorTest = init.expect(ofOperator(5) == 6).then(step).expect(ofOperator(5) == 7)
  run laterLambdaTest = init.expect(ofLambda(5) == 6).then(step).expect(ofLambda(5) == 7)
  def calls(f, k) = f(k)
  action checkBlock = all { assert(Set(5).map({ val z = n k => k + z }) == Set(5 + n)), step }
  action checkLocal = { def plus = { val z = n k => k + z } all { assert(plus(5) == 5 + n), step } }
  run laterBlockTest = init.then(checkBlock).then(checkBlock)
  run laterLocalTest = init.then(checkLocal).then(checkLocal)
  run laterElementTest = init.expect(Set(1, 2).map(b => calls({ val z = b k => k + z }, 0)) == Set(1, 2))
  // Here, each block is evaluated once.
  run laterArgumentTest = init.expect(Set(5).map({ val z = n k => k + z }) == Set(6)).then(step).expect(Set(5).map({ val z = n k => k + z }) == Set(7))
}

/// The constant of one instance needs another instance of the same module.
module shifts {
  const N: int
  def second(a, b) = b
  def inArgument(S) = S.map({ val z = 10 k => N + z + k })
  def inLocal(S) = { def f = { val z = 10 k => N + z + k } S.map(f) }
  def inLambda(S) = S.map(k => { val z = 10 N + z + k })
  def inDefinition(k) = { def add(i) = { val z = 10 N + z + i } add(k) }
  def sum(S) = S.fold(0, (a, b) => a + b)
  def outside(f, k) = f(k) + N
  def inOwn(S) = S.map({ val z = N k => k + z })
  val total = sum(inArgument(Set(1))) + sum(inLocal(Set(1))) + sum(inLambda(Set(1))) + inDefinition(1)
}
/// The same for an assumption, which goint reads before the rest.
module limits {
  const N: int
  assume more = Set(1).map({ val z = 10 k => N + z + k }) == Set(N + 11)
  val double = N * 2
}
module firstLimit {
  import limits(N = 3) as A
  pure val first = A::double
}
module chainedLimit {
  import firstLimit
  import limits(N = firstLimit::first) as B
  var n: int
  action init = n' = 0
  run assumeTest = init.expect(B::double == 12)
}
module firstShift {
  import shifts(N = 1) as A
  pure val first = A::total
  pure def addFirst(k) = A::outside(i => i, k)
  pure val ownFirst = A::inOwn(Set(0))
}
module secondShift {
  import firstShift
  import shifts(N = firstShift::first) as B
  pure val second = B::inDefinition(0)
  pure val sum = B::total
}
module chained {
  import firstShift
  import secondShift
  import shifts(N = secondShift::second) as C
  var n: int
  action init = n' = 0
  run instanceTest = init.expect(secondShift::sum == 236)
  run secondInstanceTest = init.expect(C::total == 276)
  // A definition of one instance calls another instance.
  run innerInstanceTest = init.expect(C::outside(firstShift::addFirst, 100) == 159)
  run instanceBlockTest = init.expect((firstShift::ownFirst, C::inOwn(Set(0))) == (Set(1), Set(58)))
}

/// Definitions that give an operator, which uses names of its own.
module blocks {
  var n: int
  action init = n' = 1
  def second(a, b) = b
  def twice(f, a) = f(f(a))
  def tangle(a) = { val b = a * 100 { val c = b + 1 { val d = c + 1 d + c + b } } }
  def plus3 = { val z = 3 k => k + z }
  def plusState = { val z = n * 10 { val unused = tangle(z) k => k + z } }
  def ofLocal = { val z = n + 1 { def g(k) = k * z { def h = g k => h(k) + g(z) } } }
  def ofOthers = { val z = 7 k => plus3(k) + plusState(z) }
  def ofUsed = { val z = n + 2 { def h = k => k + z { val unused = h(1) k => h(k) * z } } }
  def withParameter(f) = { val z = 5 { def h = { val unused = tangle(z) k => f(k) + z } h(1) * h(2) } }
  run closedTest = init.expect(plus3(4) == 7 and tangle(plus3(2)) + plus3(1) == 1507)
  run stateTest = init.expect(plusState(1) == 11 and tangle(1) == 303 and plusState(2) == 12)
  run localTest = init.expect(ofLocal(5) == 14 and tangle(1) == 303 and ofLocal(6) == 16)
  run usedTest = init.expect(ofUsed(5) == 24 and tangle(1) == 303 and ofUsed(6) == 27)
  run closedArgumentTest = init.expect(1.to(3).map(i => twice({ val z = 3 { val unused = tangle(z) k => k + z } }, tangle(i))) == Set(309, 609, 909))
  run othersTest = init.expect(ofOthers(5) == 25 and Set(1, 2).map(ofOthers) == Set(21, 22))
  run parameterTest = init.expect(withParameter(plus3) == 90 and withParameter(ofLocal) == 143)
  // An operator from another definition is used after calls from several depths.
  def deep(a, b, c) = { val t = a * 100 + b { ofUsed(c) + t - t } }
  def ofFirst = { def add = { val z = n + 5 k => k + z } { def h(k) = add(k) h } }
  def ofPure = { val z = 2 { def h = k => k + z { val unused = h(1) k => h(k) * z } } }
  def total(a, b, c) = ofFirst(a) + ofFirst(b) + ofFirst(c) + ofPure(a)
  run depthTest = init.expect(ofUsed(5) == 24 and deep(1, 2, 5) == 24 and twice(k => deep(k, k, k), 1) == 45)
  run firstTest = init.expect(ofFirst(0) + total(100, 100, 100) == 528 and total(1, 2, 3) == 30)
  // These operators take actions.
  action inc = n' = n + 1
  action when = { val limit = 3 (a, b) => all { n < limit, a, b } }
  def same = a => a
  def twoWays = { def one(a, b) = any { a, b } one }
  run guardTest = init.then(when(n > 0, inc)).then(when(same(n > 1), same(inc))).expect(n == 3)
  run limitTest = init.then(inc).then(inc).then(when(true, inc)).fail()
  run waysTest = init.then(twoWays(when(n > 1, inc), same(n' = 7))).expect(n == 7)
  // These operators come through others for values of any type.
  action place(k) = n' = k
  run passTest = init.then({ action f = place f(2) }).then({ action f = k => n' = n + k f(3) }).expect(n == 5)
  run passedValuesTest = init.expect({ def f = k => k + n f(1) } == n + 1 and Set(1).map(k => k + 1) == Set(2))
  action choose(c, a) = if (c) a else inc
  run passChoiceTest = init.then({ action f = choose f(n > 1, n' = 7) }).then({ action f = choose f(n > 1, n' = 7) }).expect(n == 7)
  run passManyTest = init.then({ action f = place any { f(3), f(4) } }).expect(n > 2)
  // k is a parameter of several of them.
  def hiding(k) = { def f = i => i + k f(10) }
  run hidingTest = init.expect(hiding(5) == 15)
  // The value around the operator is that of the first state in which something reads it.
  run aroundTest = init.then({ val z = n 3.reps(i => n' = n + i + z) }).expect(n == 7)
  run aroundLaterTest = init.then({ val z = n 2.reps(i => all { assert(n == z), inc }) })
  action times(f) = 3.reps(f)
  action oneByOne(f) = f(0).then(f(1)).then(f(2))
  run aroundPassedTest = init.then({ val z = n times(i => n' = n + i + z) }).expect(n == 7)
  run aroundCalledTest = init.then({ val z = n oneByOne(i => n' = n + i + z) }).expect(n == 7)
  action twoStates(f) = all { assert(f(0) == 1), inc }.then(all { assert(f(0) == 1), assert(Set(0, 1).map(f) == Set(1, 2)), inc })
  run aroundValueTest = init.then({ val z = n twoStates(i => i + z) })
  action mapsInStates(f) = all { assert(Set(0).map(f) == Set(1)), inc }.then(all { assert(Set(0, 1).map(f) == Set(1, 2)), inc })
  run aroundMapTest = init.then({ val z = n mapsInStates(i => i + z) })
  action forwards(g, a) = a.then(twoStates(i => g(i)))
  run aroundForwardedTest = init.then({ val z = n forwards(i => i + z, n' = 1) })
  // An action has a value for each use, and every other definition has one for all.
  def calls(f, k) = f(k)
  run valueOnceTest = init.then({ val c = calls(k => k + n, 0) all { assert(c == 1), inc }.then(all { assert(c == 1), inc }) })
  run definitionOnceTest = init.then({ def c = calls(k => k + n, 0) all { assert(c == 1), inc }.then(all { assert(c == 1), inc }) })
  run actionAgainTest = init.then({ action c = n == 1 all { c, inc }.then(all { not(c), inc }) })
  run actionCallAgainTest = init.then({ action c = calls(k => k == n, 1) all { c, inc }.then(all { not(c), inc }) })
  // The value is in the argument, or in the local definition.
  run insideArgumentTest = init.then(3.reps({ val z = n i => n' = n + i + z })).expect(n == 7)
  run insideArgumentAgainTest = init.then(twoStates({ val z = n i => i + z }))
  run insideNestedTest = init.then(twoStates({ val z = n i => i + z }))
  run insideLocalTest = init.then({ def f = { val z = n i => i + z } twoStates(f) })
  def value(z) = z
  run insideNamesTest = init.expect({ val z = 5 calls({ val z = n i => i + z }, z) + calls({ val z = n + 1 i => i + z }, value(z)) } == 13)
  def give(f, p) = f(p)
  // A run is no condition, so it cannot be a part of one.
  run andRunTest = init.expect(n == 1) and true
  run orRunTest = init or init
  run impliesRunTest = true implies init
  run equalRunTest = init == true
  run notEqualRunTest = init != false
  run iffRunTest = init iff true
  run notRunTest = not(init.expect(n == 1))
  run ifRunTest = if (init) true else false
  run forallRunTest = Set(0, 1).forall(k => init.then(n' = k).expect(n == k))
  run existsRunTest = Set(0, 1).exists(k => init.then(n' = k).expect(n == k))
  run setRunTest = Set(init).contains(true)
  action impossible = all { 1 > 2, n' = 1 }
  run notActionRunTest = not(impossible)
  // This is how to write these.
  run failRunTest = impossible.fail()
  run nondetRunTest = { nondet k = Set(0, 1).oneOf() init.then(n' = k).expect(n == k) }
  run andLastTest = init.then(n' = 3) and init
  run choiceArgumentTest = init.then(all { if (give(k => true, { nondet c = Set(1, 2).oneOf() c > 1 })) true else false, n' = 2 }).expect(n == 2)
  run notSetTest = { action start(v) = all { v == 1, v' = 1 } start(n) }
  // An operator that a parameter gives.
  def top = head
  run nameTest = init.expect(top([n, 3]) == 1 and Set([4]).map(top) == Set(4))
  // Nothing calls these operators.
  run unusedMistakeTest = init.expect(Set().map({ val unused = 1 / (n - n) k => k }) == Set())
  action afterStep(f) = inc.then(all { assert(f(0) == 2), inc })
  run unusedValueTest = init.then({ val z = n afterStep(i => i + z) })
  run usedMistakeTest = init.expect(Set(1).map({ val unused = 1 / (n - n) k => k }) == Set(1))
  run argumentTest = init.expect(Set(1, 2).map(i => twice({ val z = 3 { val unused = tangle(z) k => k + z + i } }, tangle(i))) == Set(311, 613))
}

// Every state lacks z. Something that reads it is a mistake, also if exists or forall already knows the result.
module lacking {
  type Found = One(int) | Nothing
  var x: int
  var z: int
  action init = x' = 1
  val isFive = z == 5
  def isFiveOr(k, n) = k == n or z == 5
  run existsTest = init.then(all { Set(1, 2).exists(k => k == 1 or z == 5), init })
  run forallTest = init.then(all { not(Set(1, 2).forall(k => k == 2 and z == 5)), init })
  run impliesTest = init.then(all { Set(1, 2).exists(k => k == 2 implies z == 5), init })
  run ifTest = init.then(all { Set(1, 2).exists(k => if (k == 1) true else z == 5), init })
  run matchTest = init.then(all { Set(One(1), Nothing).exists(k => match k { One(_) => true | Nothing => z == 5 }), init })
  run valTest = init.then(all { Set(1, 2).exists(k => k == 1 or isFive), init })
  run isFiveOrTest = init.then(all { Set(1, 2).exists(k => isFiveOr(k, 1)), init })
  run localTest = init.then({ val t = z all { Set(1, 2).exists(k => k == 1 or t == 5), init } })
  run localDefTest = init.then({ def f(k) = k == 1 or z == 5 all { Set(1, 2).exists(f), init } })
  run nestedTest = init.then(all { Set(1, 2).exists(k => k == 1 or Set(3).exists(j => z == j)), init })
  run expectTest = init.expect(Set(1, 2).exists(k => k == 1 or z == 5))
  // No variable has a value before init. A local value and an argument are read there, also if something uses them later.
  run earlyValueTest = { val t = x init.then(all { Set(1, 2).exists(k => k == 1 or t == 5), init }) }
  action initThen(p) = init.then(all { Set(1, 2).exists(k => k == 1 or p == 5), init })
  run earlyArgumentTest = initThen(x)
  // The result is known without the elements of Int, which nobody can list.
  run hiddenIntTest = init.expect(Set(1, 2).exists(k => k == 1 or Int.exists(j => j > k)))
  // Nothing reads it here.
  run otherTest = init.then(all { Set(1, 2).exists(k => k == 1 or x == 5), init })
  run emptyTest = init.then(all { not(Set().exists(k => k == 1 or z == 5)), init })
}
