// ANCHOR: runs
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
// ANCHOR_END: runs

// ANCHOR: refusals
/// Runs of the shop, with all that it must refuse.
module tickets_refusals {
  import tickets.* from "./tickets"

  var did: { step: str, buyer: str, refused: bool }
  /// why has every reason to refuse the step.
  var kind: { step: str, soldOut: bool, why: Set[str] }

  pure def unless(ok: bool, why: str): Set[str] = if (ok) Set() else Set(why)

  def whyNotChoose(b) = unless(page.get(b) == Choosing, "wrong page").union(unless(sold < SEATS, "sold out"))
  def whyNotPay(b) = unless(page.get(b) == Paying, "wrong page")

  /// Nothing changes in the shop.
  action refuse = all { sold' = sold, page' = page }

  action does(name, b, why) = all {
    did' = { step: name, buyer: b, refused: why != Set() },
    kind' = { step: name, soldOut: sold >= SEATS, why: why },
  }

  action historyInit = all {
    init,
    did' = { step: "init", buyer: "", refused: false },
    kind' = { step: "init", soldOut: false, why: Set() },
  }

  action historyStep = {
    nondet b = BUYERS.oneOf()
    any {
      all { if (whyNotChoose(b) == Set()) choose(b) else refuse, does("choose", b, whyNotChoose(b)) },
      all { if (whyNotPay(b) == Set()) pay(b) else refuse, does("pay", b, whyNotPay(b)) },
    }
  }
}
// ANCHOR_END: refusals
