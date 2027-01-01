module rules {
  const LIMIT: int

  //goint:mutant the limit is one more
  //@breaks small
  //@- n < LIMIT
  //@+ n <= LIMIT
  pure def mayAdd(n: int): bool = n < LIMIT
}
