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

  // ANCHOR: print
  action print(p) = all {
    //goint:mutant the printer does not serve bob
    //@breaks servedIfFair
    //@- waiting.contains(p)
    //@+ waiting.contains(p), p != "bob"
    waiting.contains(p),
    waiting' = waiting.exclude(Set(p)),
  }
  // ANCHOR_END: print

  action step = {
    nondet p = PEOPLE.oneOf()
    any { ask(p), print(p) }
  }

  /// Whoever waits gets the page at some time.
  temporal served = PEOPLE.forall(p =>
    waiting.contains(p) leadsTo not(waiting.contains(p)))

  /// The system does not stop as long as a step is possible.
  temporal busy = weakFair(step, waiting)
  temporal servedIfBusy = busy implies served

  /// The printer does not forget anybody.
  temporal fair = PEOPLE.forall(p => weakFair(print(p), waiting))
  temporal servedIfFair = fair implies served
}
