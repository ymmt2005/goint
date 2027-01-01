/// Sign-in with an ID token of OpenID Connect that reaches the client through a browser, as with
/// `response_type=id_token`.
///
/// The client works with two providers. One is honest. The attacker runs the other one. The victim
/// and the attacker both have an account at the honest provider.
///
/// The attacker can:
///   - let its own provider sign anything
///   - run another client of the honest provider, which the victim also uses
///   - read the ID tokens of the victim after a sign-in, for example in a log
///   - put any ID token that it knows into a response, in any browser
///   - ask the honest provider for an ID token of its own with a nonce that it learned
///
/// The model ASSUMES that the attacker cannot read a response before the client has used it, and
/// that it cannot send the victim to the honest provider with a nonce of its own and then read the
/// response. code_flow.qnt shows what happens if responses leak.
///
/// The model leaves out access tokens, and that ID tokens expire.
///
/// OpenID Connect Core 1.0: 3.1.3.7, 3.2.2.11, 5.7, 15.5.2, 16.11.
module id_token {
  /// The client compares the nonce with that of the browser session.
  const NONCE: bool
  /// An account belongs to the subject and the issuer together.
  const BY_ISSUER: bool

  val PEOPLE = Set("victim", "attacker")
  val PROVIDERS = Set("honest", "evil")
  val CLIENTS = Set("client", "evil-client")

  /// The nonce of a session has the name of the person whose browser it is.
  type IdToken = { signer: str, issuer: str, subject: str, audience: str, nonce: str }
  type Account = { issuer: str, subject: str }
  type SignIn = { browser: str, account: Account }

  /// The sessions in which a sign-in started, with the provider.
  var sessions: str -> str
  /// The ID tokens of the honest provider, and those that the attacker knows.
  var issued: Set[IdToken]
  var known: Set[IdToken]
  var signIns: Set[SignIn]

  action init = all { sessions' = Map(), issued' = Set(), known' = Set(), signIns' = Set() }

  action start(browser: str, provider: str): bool = all {
    not(browser.in(sessions.keys())),
    sessions' = sessions.put(browser, provider),
    issued' = issued, known' = known, signIns' = signIns,
  }

  /// The attacker saw this nonce in an ID token for the client, or in a request to its provider.
  def isLearned(nonce: str): bool = or {
    known.exists(t => t.audience == "client" and t.nonce == nonce),
    nonce.in(sessions.keys()) and sessions.get(nonce) == "evil",
  }

  /// The honest provider signs an ID token for the person who uses the browser. The other client
  /// chooses its nonce as it likes.
  action issue(user: str, audience: str, nonce: str): bool = all {
    audience == "client" implies or {
      nonce == user and user.in(sessions.keys()) and sessions.get(user) == "honest",
      user == "attacker" and isLearned(nonce),
    },
    val t = { signer: "honest", issuer: "honest", subject: user, audience: audience, nonce: nonce }
    all {
      not(t.in(issued)),
      issued' = issued.union(Set(t)),
      known' = if (user == "attacker" or audience == "evil-client") known.union(Set(t)) else known,
    },
    sessions' = sessions, signIns' = signIns,
  }

  /// The provider of the attacker signs an ID token. The attacker sees the nonces of those who
  /// sign in at its provider, and its own.
  action forge(issuer: str, subject: str, nonce: str): bool = all {
    nonce == "attacker" or (nonce.in(sessions.keys()) and sessions.get(nonce) == "evil"),
    val t = { signer: "evil", issuer: issuer, subject: subject, audience: "client", nonce: nonce }
    all { not(t.in(known)), known' = known.union(Set(t)) },
    sessions' = sessions, issued' = issued, signIns' = signIns,
  }

  //goint:mutant the key of any provider is good for each issuer
  //@breaks victimIsSafe
  //@- t.signer == t.issuer
  //@+ true
  def isSigned(t: IdToken): bool = t.signer == t.issuer

  def accepts(browser: str, t: IdToken): bool = and {
    isSigned(t),

    //goint:mutant the client does not compare the provider with that of the session
    //@breaks noForeignAccount
    //@- t.issuer == sessions.get(browser)
    //@+ true
    t.issuer == sessions.get(browser),

    //goint:mutant an ID token for another client is good
    //@breaks victimIsSafe
    //@- t.audience == "client"
    //@+ true
    t.audience == "client",
    NONCE implies t.nonce == browser,
  }

  //goint:mutant a session accepts another response
  //@breaks noForeignAccount
  //@- signIns.forall(s => s.browser != browser)
  //@+ true

  /// The session has no response yet. A nonce works once (3.1.3.7).
  def isOpen(browser: str): bool = signIns.forall(s => s.browser != browser)

  /// The client gets a response in a browser.
  action respond(browser: str, t: IdToken): bool = all {
    browser.in(sessions.keys()),
    t.in(known) or t.subject == browser,
    isOpen(browser),
    accepts(browser, t),
    signIns' = signIns.union(Set({
      browser: browser, account: { issuer: t.issuer, subject: t.subject },
    })),
    // The attacker may see the response later.
    known' = known.union(Set(t)),
    sessions' = sessions, issued' = issued,
  }

  action step = any {
    {
      nondet browser = PEOPLE.oneOf()
      nondet provider = PROVIDERS.oneOf()
      start(browser, provider)
    },
    {
      nondet user = PEOPLE.oneOf()
      nondet audience = CLIENTS.oneOf()
      nondet nonce = PEOPLE.oneOf()
      issue(user, audience, nonce)
    },
    {
      nondet issuer = PROVIDERS.oneOf()
      nondet subject = PEOPLE.oneOf()
      nondet nonce = PEOPLE.oneOf()
      forge(issuer, subject, nonce)
    },
    {
      nondet browser = PEOPLE.oneOf()
      nondet t = issued.union(known).oneOf()
      respond(browser, t)
    },
  }

  /// The account at the client that a person made with the honest provider.
  def isAccountOf(account: Account, person: str): bool =
    account.subject == person and (BY_ISSUER implies account.issuer == "honest")

  invariant victimIsSafe =
    signIns.forall(s => s.browser == "attacker" implies not(isAccountOf(s.account, "victim")))
  /// The victim does not work in the account of the attacker without noticing.
  invariant noForeignAccount =
    signIns.forall(s => s.browser == "victim" implies not(isAccountOf(s.account, "attacker")))

  observation victimSignsIn =
    { browser: "victim", account: { issuer: "honest", subject: "victim" } }.in(signIns)
  observation evilProviderSignsIn = signIns.exists(s => s.account.issuer == "evil")
}

module id_token_design { import id_token(NONCE = true, BY_ISSUER = true).* }
/// The attacker uses an ID token of the victim again, or gives its own to the victim.
module id_token_no_nonce { import id_token(NONCE = false, BY_ISSUER = true).* }
/// The provider of the attacker has a user with the name of the victim.
module id_token_by_subject { import id_token(NONCE = true, BY_ISSUER = false).* }
