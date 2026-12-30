/// Access tokens that are bound to a key (DPoP), and an attacker that stole one.
///
/// With each request, the client proves that it has the key: it signs a proof for this URL and
/// this time. The attacker has the token, but not the key.
///
/// The attacker can:
///   - read each token and proof that the client sends to an API of the attacker
///   - read the proofs that the honest API accepted, for example in a log
///   - run a script in the client for a while. The script cannot copy the key, but it can sign
///     with it
///
/// Nothing helps while the script runs. The question is what the attacker can do afterwards.
///
/// The model leaves out that a proof names its access token (`ath`), since there is only one, and
/// the HTTP method (`htm`). Its server accepts only the newest nonce, while a real one accepts a
/// few recent ones (8).
///
/// RFC 9449: 4.3, 8, 9, 11.1, 11.2.
module dpop {
  /// The token is bound to the key of the client. Otherwise, who has it can use it.
  const BOUND: bool
  /// A proof must have a nonce of the server, which changes from time to time. Otherwise, it
  /// has the time that the client says.
  const NONCE: bool

  /// The time, in periods in which the server accepts the same nonce, or the same time.
  val TIMES = 0.to(2)
  /// How many proofs the client's key signs.
  val MAX = 3
  val NEVER = -1

  type Proof = { key: str, url: str, time: int, id: int }

  var now: int
  var signed: int
  /// What the attacker has.
  var hasToken: bool
  var known: Set[Proof]
  var scriptRuns: bool
  /// When the script ended.
  var ended: int
  /// The proofs that the honest API accepted.
  var used: Set[Proof]
  /// Ghosts: when the attacker got in, and the proofs that worked twice.
  var gotIn: Set[int]
  var twice: Set[Proof]

  action init = all {
    now' = 0, signed' = 0, hasToken' = false, known' = Set(), scriptRuns' = false, ended' = NEVER,
    used' = Set(), gotIn' = Set(), twice' = Set(),
  }

  //goint:mutant a proof for another URL is good
  //@breaks stolenTokenIsUseless
  //@- p.url == "honest-api"
  //@+ true
  def isRightUrl(p: Proof): bool = p.url == "honest-api"

  //goint:mutant a proof with an old nonce is good
  //@breaks stolenTokenIsUseless
  //@- p.time == now
  //@+ p.time <= now
  def isFresh(p: Proof): bool = p.time == now

  def accepts(p: Proof): bool = BOUND implies and {
    //goint:mutant a proof with another key is good
    //@breaks stolenTokenIsUseless
    //@- p.key == "client"
    //@+ true
    p.key == "client",
    isRightUrl(p),
    isFresh(p),

    //goint:mutant the server does not remember proofs
    //@breaks proofWorksOnce
    //@- not(p.in(used))
    //@+ true
    not(p.in(used)),
  }

  action accept(p: Proof): bool = all {
    accepts(p),
    used' = used.union(Set(p)),
    twice' = if (BOUND and p.in(used)) twice.union(Set(p)) else twice,
  }

  /// The client uses the honest API, or the one of the attacker.
  action call(url: str): bool = all {
    signed < MAX,
    val p = { key: "client", url: url, time: now, id: signed + 1 }
    if (url == "honest-api") all { accept(p), known' = known, hasToken' = hasToken }
    else all { known' = known.union(Set(p)), hasToken' = true, used' = used, twice' = twice },
    signed' = signed + 1,
    now' = now, scriptRuns' = scriptRuns, ended' = ended, gotIn' = gotIn,
  }

  action leak(p: Proof): bool = all {
    known' = known.union(Set(p)), hasToken' = true,
    now' = now, signed' = signed, scriptRuns' = scriptRuns, ended' = ended, used' = used,
    gotIn' = gotIn, twice' = twice,
  }

  action startScript = all {
    ended == NEVER, not(scriptRuns), scriptRuns' = true, hasToken' = true,
    now' = now, signed' = signed, known' = known, ended' = ended, used' = used, gotIn' = gotIn,
    twice' = twice,
  }

  /// The script signs a proof for later. It cannot know a nonce of the future.
  action signAhead(time: int): bool = all {
    scriptRuns, signed < MAX,
    NONCE implies time <= now,
    known' = known.union(Set({ key: "client", url: "honest-api", time: time, id: signed + 1 })),
    signed' = signed + 1,
    now' = now, hasToken' = hasToken, scriptRuns' = scriptRuns, ended' = ended, used' = used,
    gotIn' = gotIn, twice' = twice,
  }

  action endScript = all {
    scriptRuns, scriptRuns' = false, ended' = now,
    now' = now, signed' = signed, hasToken' = hasToken, known' = known, used' = used,
    gotIn' = gotIn, twice' = twice,
  }

  /// The attacker uses the token from its own computer. It can sign with its own key.
  action attack(p: Proof): bool = all {
    hasToken, not(scriptRuns),
    accept(p),
    gotIn' = gotIn.union(Set(now)),
    now' = now, signed' = signed, hasToken' = hasToken, known' = known, scriptRuns' = scriptRuns,
    ended' = ended,
  }

  action tick = all {
    (now + 1).in(TIMES), now' = now + 1,
    signed' = signed, hasToken' = hasToken, known' = known, scriptRuns' = scriptRuns,
    ended' = ended, used' = used, gotIn' = gotIn, twice' = twice,
  }

  action step = any {
    { nondet url = Set("honest-api", "evil-api").oneOf() call(url) },
    { nondet p = used.oneOf() leak(p) },
    startScript,
    { nondet time = TIMES.oneOf() signAhead(time) },
    endScript,
    {
      nondet p = known.union(Set({ key: "attacker", url: "honest-api", time: now, id: 0 })).oneOf()
      attack(p)
    },
    tick,
  }

  /// The attacker gets in at most in the period in which its script ended.
  invariant stolenTokenIsUseless = gotIn.forall(t => t <= ended)
  /// RFC 9449, 11.1 says that servers can remember proofs, and that this is not always feasible.
  /// Here the API must do it, because the attacker reads its logs.
  invariant proofWorksOnce = twice == Set()

  observation clientGetsIn = used.exists(p => p.key == "client") and gotIn == Set()
  /// What remains possible: a proof that the script signed is good until the nonce changes.
  observation attackerGetsInOnce = gotIn != Set()
}

module dpop_design { import dpop(BOUND = true, NONCE = true).* }
module dpop_bearer { import dpop(BOUND = false, NONCE = true).* }
/// The script signs proofs for the future.
module dpop_no_nonce { import dpop(BOUND = true, NONCE = false).* }
