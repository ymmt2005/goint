// ANCHOR: runs
/// Runs of the shop, for tests of the code.
module tickets_histories {
  import tickets.* from "./tickets"

  action historyInit = init
  action historyStep = step
}
// ANCHOR_END: runs

// ANCHOR: refusals
/// Runs of the shop, with all that it must refuse.
module tickets_refusals {
  import tickets.* from "./tickets"

  /// Every reason to refuse the last step.
  var why: Set[str]

  pure def unless(ok: bool, reason: str): Set[str] = if (ok) Set() else Set(reason)

  def whyNotChoose(b) = unless(page.get(b) == Choosing, "wrong page").union(unless(sold < SEATS, "sold out"))
  def whyNotPay(b) = unless(page.get(b) == Paying, "wrong page")

  /// Nothing changes in the shop.
  action refuse = all { sold' = sold, page' = page }

  action tryToChoose(b) = all { if (whyNotChoose(b) == Set()) choose(b) else refuse, why' = whyNotChoose(b) }
  action tryToPay(b) = all { if (whyNotPay(b) == Set()) pay(b) else refuse, why' = whyNotPay(b) }

  action historyInit = all { init, why' = Set() }

  action historyStep = {
    nondet b = BUYERS.oneOf()
    any { tryToChoose(b), tryToPay(b) }
  }
}
// ANCHOR_END: refusals
