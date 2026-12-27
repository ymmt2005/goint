/// A shop with any number of seats and buyers.
module shop {
  const SEATS: int
  const BUYERS: Set[int]

  type Page = Choosing | Paying | Done

  var sold: int
  var page: int -> Page

  action init = all { sold' = 0, page' = BUYERS.mapBy(_ => Choosing) }

  action choose(b) = all { page.get(b) == Choosing, sold < SEATS, sold' = sold, page' = page.set(b, Paying) }

  action pay(b) = all {
    page.get(b) == Paying,
    sold' = if (sold < SEATS) sold + 1 else sold,
    page' = page.set(b, Done),
  }

  action step = {
    nondet b = BUYERS.oneOf()
    any { choose(b), pay(b) }
  }

  invariant neverOversold = sold <= SEATS
  observation soldOut = sold == SEATS
}

module small {
  import shop(SEATS = 2, BUYERS = 1.to(4)).*
}

module huge {
  import shop(SEATS = 10, BUYERS = 1.to(20)).*
}
