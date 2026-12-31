/// Two people buy tickets for a show with one seat left.
module tickets {
  type Page = Choosing | Paying | Done

  val SEATS = 1
  val BUYERS = Set("ann", "bob")

  /// How many tickets are sold.
  var sold: int
  /// The page that each buyer is on.
  var page: str -> Page

  action init = all {
    sold' = 0,
    page' = BUYERS.mapBy(_ => Choosing),
  }

  // ANCHOR: choose
  /// The shop lets a buyer go on to pay if there is a seat.
  action choose(b) = all {
    //goint:refuses wrong page
    page.get(b) == Choosing,
    //goint:refuses sold out
    sold < SEATS,
    sold' = sold,
    page' = page.set(b, Paying),
  }
  // ANCHOR_END: choose

  // ANCHOR: pay
  /// The payment arrives. Without a seat, the buyer gets the money back.
  action pay(b) =
    // Whether the buyer gets a ticket.
    //goint:answer sold < SEATS
    all {
      //goint:refuses wrong page
      page.get(b) == Paying,

      //goint:mutant a payment does not look for a seat
      //@breaks neverOversold
      //@- if (sold < SEATS) sold + 1 else sold
      //@+ sold + 1
      sold' = if (sold < SEATS) sold + 1 else sold,
      page' = page.set(b, Done),
    }
  // ANCHOR_END: pay

  action step = {
    nondet b = BUYERS.oneOf()
    any { choose(b), pay(b) }
  }

  invariant neverOversold = sold <= SEATS
  observation soldOut = sold == SEATS

  // ANCHOR: tests
  /// Both choose the last seat before one of them pays.
  run lastSeatTest = init
    .then(choose("ann"))
    .then(choose("bob"))
    .then(pay("ann"))
    .then(pay("bob"))
    .expect(sold == 1)

  run tooLateTest = init
    .then(choose("ann"))
    .then(pay("ann"))
    .then(choose("bob"))
    .fail()
  // ANCHOR_END: tests
}
