/// What a ticket costs, in cents.
module prices {
  pure def price(age: int, member: bool): int =
    if (age < 6) 0
    else if (age < 18 or member) 800
    else 1200

  /// Every kind of person, for tests of the code.
  pure val cases = tuples(Set(0, 5, 6, 17, 18, 80), Set(true, false)).map(((age, member)) => {
    { age: age, member: member, want: price(age, member) }
  })
}
