// ANCHOR: model
/// One printer for two people.
module printer {
  val PEOPLE = Set("ann", "bob")

  /// Who has asked for a page and does not have it yet.
  var waiting: Set[str]

  action init = waiting' = Set()

  action ask(p) = all {
    not(waiting.contains(p)),
    waiting' = waiting.union(Set(p)),
  }

  action print(p) = all {
    waiting.contains(p),
    waiting' = waiting.exclude(Set(p)),
  }

  action step = {
    nondet p = PEOPLE.oneOf()
    any { ask(p), print(p) }
  }
  // ANCHOR_END: model

  // ANCHOR: served
  /// Whoever waits gets the page at some time.
  temporal served = PEOPLE.forall(p =>
    waiting.contains(p) leadsTo not(waiting.contains(p)))
  // ANCHOR_END: served

  // ANCHOR: busy
  /// The system does not stop as long as a step is possible.
  temporal busy = weakFair(step, waiting)
  temporal servedIfBusy = busy implies served
  // ANCHOR_END: busy

  // ANCHOR: fair
  /// The printer does not forget anybody.
  temporal fair = PEOPLE.forall(p => weakFair(print(p), waiting))
  temporal servedIfFair = fair implies served
  // ANCHOR_END: fair
}
