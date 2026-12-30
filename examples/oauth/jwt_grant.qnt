/// The JWT bearer grant: an identity provider signs an assertion about a user, and a service
/// exchanges it for an access token of the authorization server.
///
/// The authorization server trusts two providers. The provider of a partner has users of its
/// own, and the attacker controls it. The victim has an account at the honest provider, and also
/// uses a service of the attacker with it.
///
/// The attacker can:
///   - use the assertions that the honest provider makes for the attacker's service
///   - let the partner's provider sign anything
///   - read assertions that the server accepted, for example in a log
///   - exchange an assertion itself. The server does not authenticate the client, which RFC 7523,
///     3.1 leaves open
///
/// The model leaves out scopes, and how the server came to trust the providers.
///
/// RFC 7523: 2.1, 3, 3.1. OpenID Connect Core 1.0: 5.7.
module jwt_grant {
  /// The server only takes assertions that name it as the audience.
  const AUDIENCE: bool
  /// An account belongs to the subject and the issuer together. RFC 7523 does not say this, but
  /// OpenID Connect Core, 5.7 has the same rule for ID tokens.
  const BY_ISSUER: bool

  val PROVIDERS = Set("honest", "partner")
  /// The server has the name "server".
  val AUDIENCES = Set("server", "evil-service")
  /// How many assertions there are.
  val MAX = 3

  type Assertion = { signer: str, issuer: str, subject: str, audience: str, id: int }

  var count: int
  /// The assertions that the victim's own service has, and those that the attacker has.
  var genuine: Set[Assertion]
  var known: Set[Assertion]
  /// The assertions that the server accepted and did not forget yet.
  var remembered: Set[Assertion]
  var expired: Set[int]
  /// Ghosts: who got a token for the account of the victim, and the assertions that worked twice.
  var victimTokens: Set[str]
  var accepted: Set[int]
  var twice: Set[int]

  action init = all {
    count' = 0, genuine' = Set(), known' = Set(), remembered' = Set(), expired' = Set(),
    victimTokens' = Set(), accepted' = Set(), twice' = Set(),
  }

  action sameServer = all {
    remembered' = remembered, expired' = expired, victimTokens' = victimTokens,
    accepted' = accepted, twice' = twice,
  }

  /// The honest provider signs an assertion about the victim.
  action vouch(audience: str): bool = all {
    count < MAX,
    val a = {
      signer: "honest", issuer: "honest", subject: "victim", audience: audience, id: count + 1,
    }
    all {
      genuine' = if (audience == "server") genuine.union(Set(a)) else genuine,
      known' = if (audience == "server") known else known.union(Set(a)),
    },
    count' = count + 1,
    sameServer,
  }

  /// The provider of the partner signs what the attacker wants.
  action forge(issuer: str, audience: str): bool = all {
    count < MAX,
    known' = known.union(Set({
      signer: "partner", issuer: issuer, subject: "victim", audience: audience, id: count + 1,
    })),
    count' = count + 1,
    genuine' = genuine,
    sameServer,
  }

  def accepts(a: Assertion): bool = and {
    //goint:mutant the key of any trusted provider is good for each issuer
    //@breaks victimIsSafe
    //@- a.signer == a.issuer
    //@+ a.signer.in(PROVIDERS)
    a.signer == a.issuer,
    AUDIENCE implies a.audience == "server",

    //goint:mutant the server accepts an expired assertion of a provider
    //@breaks assertionWorksOnce
    //@- not(a.id.in(expired))
    //@+ true
    not(a.id.in(expired)),

    //goint:mutant the server does not remember the assertions of providers
    //@breaks assertionWorksOnce
    //@- not(a.in(remembered))
    //@+ true
    not(a.in(remembered)),
  }

  def isVictim(a: Assertion): bool =
    a.subject == "victim" and (BY_ISSUER implies a.issuer == "honest")

  action exchange(who: str, a: Assertion): bool = all {
    accepts(a),
    remembered' = remembered.union(Set(a)),
    victimTokens' = if (isVictim(a)) victimTokens.union(Set(who)) else victimTokens,
    accepted' = accepted.union(Set(a.id)),
    twice' = if (a.id.in(accepted)) twice.union(Set(a.id)) else twice,
    count' = count, expired' = expired, genuine' = genuine, known' = known,
  }

  action leak(a: Assertion): bool = all {
    known' = known.union(Set(a)), genuine' = genuine, count' = count, sameServer,
  }

  /// An assertion expires. The server need not remember it any longer.
  action expire(id: int): bool = all {
    id <= count, not(id.in(expired)),
    expired' = expired.union(Set(id)),
    remembered' = remembered.filter(a => a.id != id),
    count' = count, genuine' = genuine, known' = known, victimTokens' = victimTokens,
    accepted' = accepted, twice' = twice,
  }

  action step = any {
    { nondet audience = AUDIENCES.oneOf() vouch(audience) },
    {
      nondet issuer = PROVIDERS.oneOf()
      nondet audience = AUDIENCES.oneOf()
      forge(issuer, audience)
    },
    { nondet a = genuine.oneOf() exchange("service", a) },
    { nondet a = known.oneOf() exchange("attacker", a) },
    { nondet a = remembered.oneOf() leak(a) },
    { nondet id = 1.to(MAX).oneOf() expire(id) },
  }

  invariant victimIsSafe = not("attacker".in(victimTokens))
  /// RFC 7523 leaves it to the server whether it remembers assertions. Here it must, because the
  /// attacker reads its logs.
  invariant assertionWorksOnce = twice == Set()

  observation serviceGetsToken = "service".in(victimTokens)
  observation partnerIsAccepted = remembered.exists(a => a.issuer == "partner")
}

module jwt_grant_design { import jwt_grant(AUDIENCE = true, BY_ISSUER = true).* }
/// The attacker's service uses the assertion that it got from the victim.
module jwt_grant_any_audience { import jwt_grant(AUDIENCE = false, BY_ISSUER = true).* }
/// The partner has a user with the name of the victim.
module jwt_grant_by_subject { import jwt_grant(AUDIENCE = true, BY_ISSUER = false).* }
