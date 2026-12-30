/// A server replaces the key with which it signs tokens, while others verify them.
///
/// The server publishes its public keys. A verifier keeps a copy for a while, so it can miss a
/// new key, or still trust an old one.
///
/// The attacker has the old key, and signs tokens with it.
///
/// The model has one verifier. It ASSUMES that the verifier can always get the keys, and that all
/// clocks agree.
///
/// OpenID Connect Core 1.0: 10.1.1.
module key_rotation {
  /// After the server has published the new key, it waits until each copy has it. Only then does
  /// it sign with it.
  const WAITS: bool
  /// The server keeps the old key published until the last token of it has expired.
  const KEEPS_OLD: bool
  /// A verifier gets the keys again if it sees a key that it does not know.
  const FETCHES_UNKNOWN: bool

  val END = 7
  /// How long a token is good, and how long a verifier uses its copy.
  val LIFETIME = 2
  val COPY_LIFETIME = 2
  val NEVER = -1

  type Key = Old | New
  /// `until` is the last time at which the token is good.
  type Token = { key: Key, until: int }

  var now: int
  var published: Set[Key]
  var signer: Key
  /// The copy of a verifier, and when it got it.
  var copy: Set[Key]
  var copied: int
  /// The good tokens of the server.
  var tokens: Set[Token]
  /// When the server published the new key, signed with it first, and withdrew the old one.
  var publishedAt: int
  var switchedAt: int
  var withdrawnAt: int
  /// Ghosts: a verifier refused a good token, and accepted the old key long after its end.
  var refusedGood: bool
  var acceptedOld: bool

  action init = all {
    now' = 0, published' = Set(Old), signer' = Old, copy' = Set(Old), copied' = 0,
    tokens' = Set(), publishedAt' = NEVER, switchedAt' = NEVER, withdrawnAt' = NEVER,
    refusedGood' = false, acceptedOld' = false,
  }

  action sameVerifier = all {
    copy' = copy, copied' = copied, refusedGood' = refusedGood, acceptedOld' = acceptedOld,
  }

  action publish = all {
    publishedAt == NEVER,
    published' = published.union(Set(New)), publishedAt' = now,
    now' = now, signer' = signer, tokens' = tokens, switchedAt' = switchedAt,
    withdrawnAt' = withdrawnAt, sameVerifier,
  }

  action switch = all {
    signer == Old,
    publishedAt != NEVER,

    //goint:mutant the server signs with a new key too early
    //@model key_rotation_design
    //@breaks goodTokensAreAccepted
    //@- WAITS implies now >= publishedAt + COPY_LIFETIME
    //@+ WAITS implies now > publishedAt
    WAITS implies now >= publishedAt + COPY_LIFETIME,
    signer' = New, switchedAt' = now,
    now' = now, published' = published, tokens' = tokens, publishedAt' = publishedAt,
    withdrawnAt' = withdrawnAt, sameVerifier,
  }

  action withdraw = all {
    signer == New, withdrawnAt == NEVER,

    //goint:mutant the server withdraws the old key while its last token is good
    //@model key_rotation_design
    //@breaks goodTokensAreAccepted
    //@- KEEPS_OLD implies now > switchedAt + LIFETIME
    //@+ KEEPS_OLD implies now >= switchedAt + LIFETIME
    KEEPS_OLD implies now > switchedAt + LIFETIME,
    published' = published.exclude(Set(Old)), withdrawnAt' = now,
    now' = now, signer' = signer, tokens' = tokens, publishedAt' = publishedAt,
    switchedAt' = switchedAt, sameVerifier,
  }

  action sign = all {
    tokens' = tokens.union(Set({ key: signer, until: now + LIFETIME })),
    now' = now, published' = published, signer' = signer, publishedAt' = publishedAt,
    switchedAt' = switchedAt, withdrawnAt' = withdrawnAt, sameVerifier,
  }

  /// A verifier gets a token of the server, or one of the attacker.
  action verify(token: Token): bool = {
    val isStale = now >= copied + COPY_LIFETIME
    val fetches = isStale or (FETCHES_UNKNOWN and not(token.key.in(copy)))

    //goint:mutant a verifier never forgets a key
    //@model key_rotation_design
    //@breaks oldKeyEnds
    //@- if (fetches) published else copy
    //@+ if (fetches) copy.union(published) else copy
    val current = if (fetches) published else copy
    val isGood = token.in(tokens)
    all {
      copy' = current,
      copied' = if (fetches) now else copied,
      refusedGood' = (refusedGood or (isGood and not(token.key.in(current)))),
      acceptedOld' = (acceptedOld or and {
        token.key == Old, token.key.in(current),
        withdrawnAt != NEVER, now >= withdrawnAt + COPY_LIFETIME,
      }),
      now' = now, published' = published, signer' = signer, tokens' = tokens,
      publishedAt' = publishedAt, switchedAt' = switchedAt, withdrawnAt' = withdrawnAt,
    }
  }

  action tick = all {
    now < END, now' = now + 1,
    tokens' = tokens.filter(t => t.until > now),
    published' = published, signer' = signer, publishedAt' = publishedAt,
    switchedAt' = switchedAt, withdrawnAt' = withdrawnAt, sameVerifier,
  }

  action step = any {
    publish, switch, withdraw, sign, tick,
    {
      nondet token = tokens.union(Set({ key: Old, until: END })).oneOf()
      verify(token)
    },
  }

  /// The rotation disturbs nobody.
  invariant goodTokensAreAccepted = not(refusedGood)
  /// Who has the old key cannot use it for long after its end.
  invariant oldKeyEnds = not(acceptedOld)

  observation rotationEnds = published == Set(New) and copy == Set(New) and tokens != Set()
  /// What remains possible: a verifier trusts the old key until its copy is too old.
  observation oldKeyInCopy = withdrawnAt != NEVER and Old.in(copy)
}

module key_rotation_design {
  import key_rotation(WAITS = true, KEEPS_OLD = true, FETCHES_UNKNOWN = false).*
}
/// The verifiers do what OpenID Connect says, so the server need not wait.
module key_rotation_fetch {
  import key_rotation(WAITS = false, KEEPS_OLD = true, FETCHES_UNKNOWN = true).*
}
/// The server signs with the new key while the verifier has a copy without it.
module key_rotation_at_once {
  import key_rotation(WAITS = false, KEEPS_OLD = true, FETCHES_UNKNOWN = false).*
}
/// The server withdraws the old key while tokens of it are still good.
module key_rotation_withdrawn_early {
  import key_rotation(WAITS = true, KEEPS_OLD = false, FETCHES_UNKNOWN = false).*
}
