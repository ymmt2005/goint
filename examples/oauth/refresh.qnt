/// Refresh tokens of a public client, with a thief.
///
/// With each refresh, the client gets a new refresh token, and the old one ends. If somebody
/// stole a refresh token, sooner or later the server sees the same one again. It cannot know
/// who is the thief, so it ends the grant.
///
/// This is one of the two methods for public clients. The other one binds the refresh token to a
/// key of the client. dpop.qnt has that for access tokens.
///
/// The attacker can copy any refresh token that the client has.
///
/// The model leaves out scopes, and that tokens expire.
///
/// RFC 9700: 4.14.2. OAuth 2.1 (draft 18): 4.3.1. RFC 7009: 2.1.
module refresh {
  /// Each refresh gives a new refresh token.
  const ROTATES: bool
  /// The server ends the grant if it sees an old refresh token.
  const DETECTS: bool
  /// The server checks a refresh token and replaces it in one transaction.
  const ATOMIC: bool

  /// The number of the last token that the server gives out, to keep the model finite.
  val LAST = 3
  val HOLDERS = Set("client", "attacker")

  /// The server honors the grant.
  var alive: bool
  /// Each refresh gives an access token and a refresh token with the same number. This is the
  /// number of the last ones.
  var newest: int
  /// The refresh tokens that were replaced.
  var spent: Set[int]
  /// The access tokens that work.
  var access: Set[int]
  /// The refresh tokens that somebody knows.
  var held: str -> Set[int]
  /// Requests that the server found to be good, but did not answer yet.
  var checked: Set[(str, int)]
  /// Ghosts: who sent which refresh token, those that worked twice, and whether the user
  /// signed out.
  var sent: Set[(str, int)]
  var twice: Set[int]
  var signedOut: bool

  action init = all {
    alive' = true, newest' = 0, spent' = Set(), access' = Set(0),
    held' = Map("client" -> Set(0), "attacker" -> Set()),
    checked' = Set(), sent' = Set(), twice' = Set(), signedOut' = false,
  }

  /// The server gives out new tokens. The answer may get lost on its way.
  action exchange(who: str, token: int, arrives: bool): bool = {
    val new = newest + 1
    all {
      new <= LAST,
      newest' = new,
      access' = access.union(Set(new)),
      spent' = if (ROTATES) spent.union(Set(token)) else spent,
      held' = if (ROTATES and arrives) held.setBy(who, h => h.union(Set(new))) else held,
      twice' = if (token.in(spent)) twice.union(Set(token)) else twice,
      alive' = alive,
    }
  }

  action endGrant = all {
    //goint:mutant the end of a grant leaves its access tokens
    //@breaks deadGrantHasNoTokens
    //@- alive' = false, access' = Set()
    //@+ alive' = false, access' = access
    alive' = false, access' = Set(),
    newest' = newest, spent' = spent, held' = held, twice' = twice,
  }

  action nothing = all {
    alive' = alive, access' = access,
    newest' = newest, spent' = spent, held' = held, twice' = twice,
  }

  //goint:mutant the server accepts an old refresh token
  //@breaks tokenWorksOnce
  //@- token.in(spent)
  //@+ false
  def isReplay(token: int): bool = token.in(spent)

  /// Somebody sends a refresh token to the server. The client always takes its newest one.
  action send(who: str, token: int, arrives: bool): bool = all {
    token.in(held.get(who)),
    who == "client" implies held.get(who).forall(t => t <= token),
    sent' = sent.union(Set((who, token))),
    if (isReplay(token)) all { if (DETECTS) endGrant else nothing, checked' = checked }
    else if (not(alive)) all { nothing, checked' = checked }
    else if (ATOMIC) all { exchange(who, token, arrives), checked' = checked }
    else all { nothing, checked' = checked.union(Set((who, token))) },
    signedOut' = signedOut,
  }

  /// Without a transaction, the server answers later, and does not check again.
  action answer(who: str, token: int, arrives: bool): bool = all {
    (who, token).in(checked),
    checked' = checked.exclude(Set((who, token))),
    exchange(who, token, arrives),
    sent' = sent, signedOut' = signedOut,
  }

  action steal(token: int): bool = all {
    token.in(held.get("client")),
    held' = held.setBy("attacker", h => h.union(Set(token))),
    alive' = alive, newest' = newest, spent' = spent, access' = access, checked' = checked,
    sent' = sent, twice' = twice, signedOut' = signedOut,
  }

  /// The user signs out, and the client revokes its refresh token.
  action signOut = all {
    alive, endGrant, signedOut' = true, checked' = checked, sent' = sent,
  }

  action step = {
    nondet who = HOLDERS.oneOf()
    nondet token = 0.to(LAST).oneOf()
    nondet arrives = Set(true, false).oneOf()
    any { send(who, token, arrives), answer(who, token, arrives), steal(token), signOut }
  }

  invariant tokenWorksOnce = twice == Set()
  /// If both use the same refresh token, the thief loses the access again.
  invariant theftIsNoticed = 0.to(LAST).forall(t =>
    HOLDERS.forall(h => (h, t).in(sent)) implies not(alive))
  /// RFC 7009, 2.1 says that a server which can revoke access tokens should do so when a client
  /// revokes its refresh token. The model does it whenever a grant ends.
  invariant deadGrantHasNoTokens = not(alive) implies access == Set()

  observation clientKeepsAccess = alive and newest == LAST and LAST.in(held.get("client"))
  /// What remains possible: the thief has access until the client refreshes again.
  observation thiefHasAccess =
    alive and held.get("attacker").exclude(held.get("client")) != Set()
  /// The price: a client that did not get the answer tries again, and loses its grant.
  observation lostAnswerEndsGrant = not(alive) and not(signedOut) and held.get("attacker") == Set()
}

module refresh_design { import refresh(ROTATES = true, DETECTS = true, ATOMIC = true).* }
/// The client and the thief use the same refresh token forever.
module refresh_no_rotation { import refresh(ROTATES = false, DETECTS = true, ATOMIC = true).* }
/// An old refresh token is refused, but the thief keeps the new one.
module refresh_no_detection { import refresh(ROTATES = true, DETECTS = false, ATOMIC = true).* }
/// Two requests at the same time both pass the check.
module refresh_not_atomic { import refresh(ROTATES = true, DETECTS = true, ATOMIC = false).* }
