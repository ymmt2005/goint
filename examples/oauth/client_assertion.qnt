/// Client authentication with a signed JWT, which OpenID Connect calls `private_key_jwt`.
///
/// The client works with two authorization servers, and signs with the same key for both. One
/// is honest. The attacker runs the other one, and wants to get in to the honest one as the
/// client.
///
/// The attacker can:
///   - read each assertion with which the client authenticates at the attacker's server
///   - claim any URL as its token endpoint, in the metadata that the client reads. It cannot
///     claim the issuer of another server, since the client compares the issuer with the place of
///     the metadata
///   - read assertions that the honest server accepted, for example in a log
///   - read signed authorization requests, which go through a browser
///
/// The attack needs an endpoint other than the token endpoint, such as the one for pushed
/// authorization requests (RFC 9126). The client sends its assertion there, to the attacker. But
/// the audience is the token endpoint, and the attacker claims that this is the one of the honest
/// server.
///
/// The model leaves out what a client does after it got in.
///
/// RFC 7523: 3. RFC 10070: 1, 4. RFC 9101: 10.8. RFC 8414: 3.3. OpenID Connect Core 1.0: 9.
module client_assertion {
  /// The audience is the issuer of the server. Otherwise it is the token endpoint that the
  /// metadata of the server names, as RFC 7523 allowed.
  const ISSUER_ONLY: bool

  val SERVERS = Set("honest", "evil")
  val ENDPOINTS = Set("honest/token", "evil/token")
  /// How many JWTs the client signs.
  val MAX = 3

  /// What the client signs with its key. RFC 9101, 10.8 says how a server can tell the two apart:
  /// by the subject, by an explicit type, or by separate keys. The audience does not help, since
  /// it is the issuer in both.
  type Purpose = Login | AuthorizationRequest
  type Jwt = { purpose: Purpose, audience: str, id: int }

  /// The JWTs that are on their way to the honest server.
  var onTheWay: Set[Jwt]
  var signed: int
  var known: Set[Jwt]
  /// The JWTs that the honest server accepted and did not forget yet.
  var remembered: Set[Jwt]
  var expired: Set[int]
  /// Ghosts: who got in, and the JWTs that worked twice.
  var loggedIn: Set[str]
  var accepted: Set[int]
  var twice: Set[int]

  action init = all {
    onTheWay' = Set(), signed' = 0, known' = Set(), remembered' = Set(), expired' = Set(),
    loggedIn' = Set(), accepted' = Set(), twice' = Set(),
  }

  action sameServer = all {
    remembered' = remembered, expired' = expired, loggedIn' = loggedIn, accepted' = accepted,
    twice' = twice,
  }

  /// The client authenticates at an endpoint of a server, for example the one for pushed
  /// authorization requests. The metadata of the server also names a token endpoint.
  action authenticate(server: str, endpoint: str): bool = all {
    signed < MAX,
    server == "honest" implies endpoint == "honest/token",
    val jwt = {
      purpose: Login, audience: if (ISSUER_ONLY) server else endpoint, id: signed + 1,
    }
    all {
      onTheWay' = if (server == "honest") onTheWay.union(Set(jwt)) else onTheWay,
      known' = if (server == "evil") known.union(Set(jwt)) else known,
    },
    signed' = signed + 1,
    sameServer,
  }

  /// The client sends a browser to the honest server with a signed request.
  action requestAuthorization = all {
    signed < MAX,
    known' = known.union(Set({ purpose: AuthorizationRequest, audience: "honest", id: signed + 1 })),
    signed' = signed + 1,
    onTheWay' = onTheWay,
    sameServer,
  }

  def isForUs(jwt: Jwt): bool =
    jwt.audience == "honest" or (not(ISSUER_ONLY) and jwt.audience == "honest/token")

  def accepts(jwt: Jwt): bool = and {
    isForUs(jwt),

    //goint:mutant a signed authorization request is good as a login
    //@breaks attackerIsRefused
    //@- jwt.purpose == Login
    //@+ true
    jwt.purpose == Login,

    //goint:mutant the server accepts an expired assertion of a client
    //@breaks assertionWorksOnce
    //@- not(jwt.id.in(expired))
    //@+ true
    not(jwt.id.in(expired)),

    //goint:mutant the server does not remember the assertions of clients
    //@breaks assertionWorksOnce
    //@- not(jwt.in(remembered))
    //@+ true
    not(jwt.in(remembered)),
  }

  /// The honest server lets somebody in.
  action logIn(who: str, jwt: Jwt): bool = all {
    accepts(jwt),
    remembered' = remembered.union(Set(jwt)),
    loggedIn' = loggedIn.union(Set(who)),
    accepted' = accepted.union(Set(jwt.id)),
    twice' = if (jwt.id.in(accepted)) twice.union(Set(jwt.id)) else twice,
    expired' = expired, signed' = signed,
  }

  action arrive(jwt: Jwt): bool = all {
    logIn("client", jwt), onTheWay' = onTheWay.exclude(Set(jwt)), known' = known,
  }

  action attack(jwt: Jwt): bool = all {
    logIn("attacker", jwt), onTheWay' = onTheWay, known' = known,
  }

  action leak(jwt: Jwt): bool = all {
    known' = known.union(Set(jwt)), onTheWay' = onTheWay, signed' = signed, sameServer,
  }

  /// A JWT expires. The server need not remember it any longer.
  action expire(id: int): bool = all {
    id <= signed, not(id.in(expired)),
    expired' = expired.union(Set(id)),
    remembered' = remembered.filter(j => j.id != id),
    onTheWay' = onTheWay, signed' = signed, known' = known, loggedIn' = loggedIn,
    accepted' = accepted, twice' = twice,
  }

  action step = any {
    {
      nondet server = SERVERS.oneOf()
      nondet endpoint = ENDPOINTS.oneOf()
      authenticate(server, endpoint)
    },
    requestAuthorization,
    { nondet jwt = onTheWay.oneOf() arrive(jwt) },
    { nondet jwt = known.oneOf() attack(jwt) },
    { nondet jwt = remembered.oneOf() leak(jwt) },
    { nondet id = 1.to(MAX).oneOf() expire(id) },
  }

  invariant attackerIsRefused = not("attacker".in(loggedIn))
  /// RFC 7523 leaves it to the server whether it remembers assertions. OpenID Connect Core, 9
  /// wants each one to work once. Here the server must do it, because the attacker reads its logs.
  invariant assertionWorksOnce = twice == Set()

  observation clientLogsIn = "client".in(loggedIn)
  observation attackerKnowsLogin = known.exists(j => j.purpose == Login and j.audience != "honest")
}

module client_assertion_design { import client_assertion(ISSUER_ONLY = true).* }
/// The attacker's server claims the token endpoint of the honest one. When the client
/// authenticates at another endpoint of the attacker, its assertion is good at the honest server.
module client_assertion_token_endpoint { import client_assertion(ISSUER_ONLY = false).* }
