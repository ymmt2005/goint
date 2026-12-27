/// Runs of the shop, for tests of the code.
module tickets_histories {
  import tickets.* from "./tickets"

  /// What the last step did, so that a test can do the same.
  var did: { step: str, buyer: str }
  /// The histories have a step for each value of this.
  var kind: { step: str, soldOut: bool }

  action does(name, b) = all {
    did' = { step: name, buyer: b },
    kind' = { step: name, soldOut: sold >= SEATS },
  }

  action historyInit = all {
    init,
    did' = { step: "init", buyer: "" },
    kind' = { step: "init", soldOut: false },
  }

  action historyStep = {
    nondet b = BUYERS.oneOf()
    any {
      all { choose(b), does("choose", b) },
      all { pay(b), does("pay", b) },
    }
  }
}
