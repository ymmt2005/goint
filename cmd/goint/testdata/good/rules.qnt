module rules {
  const LIMIT: int
  pure def mayAdd(n: int): bool = n < LIMIT
}
