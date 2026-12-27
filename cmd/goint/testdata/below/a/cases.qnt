module m_cases {
  import part.* from "../b/part"
  pure val cases = 0.to(2).map(n => (n, after(n)))
}
