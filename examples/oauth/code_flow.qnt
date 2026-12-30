/// The authorization code flow of OAuth 2.1 with an attacker.
///
/// A public client, such as a desktop app, works with two authorization servers. One is
/// honest. The attacker runs the other one. Both the victim and the attacker have an
/// account at the honest server, and both use the client, each in their own browser.
///
/// The attacker can:
///   - send the victim's browser to the honest server with a request that it wrote
///   - send any browser back to the client with a response that it wrote
///   - redeem codes itself, because a public client has no secret
///   - read every response to a client, if responses LEAK
///
/// The model ASSUMES that the attacker cannot read the requests that a browser sends to the
/// honest server. That is attacker A4 of RFC 9700. It would know the code challenge of the victim's
/// flow, and PKCE would not stop it from signing the victim in to the attacker's account.
///
/// If the server asks people, the model also ASSUMES something about the victim. See ATTENTIVE.
///
/// The model leaves out `state`, since PKCE also stops forged responses (RFC 9700, 4.7.1). It
/// also leaves out scopes, refresh tokens, the checks of the redirect URI and the client ID, that
/// a code expires, and that a second use of a code should revoke its tokens (RFC 6749, 4.1.2).
///
/// RFC 7636 (PKCE), RFC 9207 (iss), RFC 9700 (best current practice): 2.1.1, 4.4, 4.5, 4.7, 4.8.
module code_flow {
  /// The server wants a code challenge, and compares it with the verifier.
  const PKCE: bool
  /// The server also takes requests without a code challenge, as from old clients. Then it has
  /// nothing to compare the verifier with, and ignores it.
  const PKCE_OPTIONAL: bool
  /// The response names the server that sent it, and the client compares that.
  const ISS: bool
  /// Others can read the responses to the client: another app has the same URI scheme, or
  /// the URL ends up in a log.
  const LEAK: bool
  /// The server asks people before it issues a code. The victim does not agree if it is not
  /// signing in at this server.
  const CONSENT: bool
  /// The victim also never takes a request of the attacker for its own while it is signing in.
  /// No page can ensure that, since both requests look the same (RFC 9700, 4.5.4).
  const ATTENTIVE: bool

  val PEOPLE = Set("victim", "attacker")
  val SERVERS = Set("honest", "evil")
  /// The name of a flow also stands for its code verifier, and for the challenge that
  /// belongs to it.
  val FLOWS = Set("flow1", "flow2")
  /// A verifier that the attacker made up.
  val MADE_UP = "made up"
  /// What a request without a code challenge has.
  val NO_CHALLENGE = "none"

  type Flow = { browser: str, server: str }
  /// A code of the honest server. The model does not tell codes apart that the same person
  /// got for the same challenge.
  type Code = { user: str, challenge: str }
  /// Who holds an access token of the honest server, and the code that it came from.
  type Token = { holder: str, code: Code }

  /// The flows that the client started.
  var flows: str -> Flow
  /// The codes that the honest server issued, and those that it exchanged for a token.
  var issued: Set[Code]
  var redeemed: Set[Code]
  var tokens: Set[Token]
  /// What the attacker learned.
  var knownCodes: Set[Code]
  var knownVerifiers: Set[str]
  /// A ghost: the codes that gave more than one token.
  var reused: Set[Code]

  action init = all {
    flows' = Map(), issued' = Set(), redeemed' = Set(), tokens' = Set(),
    knownCodes' = Set(), knownVerifiers' = Set(MADE_UP), reused' = Set(),
  }

  /// The client sends a browser to a server.
  action start(flow: str, browser: str, server: str): bool = all {
    not(flow.in(flows.keys())),
    flows' = flows.put(flow, { browser: browser, server: server }),
    issued' = issued, redeemed' = redeemed, tokens' = tokens,
    knownCodes' = knownCodes, knownVerifiers' = knownVerifiers, reused' = reused,
  }

  /// The attacker can write a request with this challenge: it made the challenge, or the
  /// client sent it to the attacker's server or to the attacker's browser.
  def attackerCanAsk(challenge: str): bool = or {
    challenge.in(Set(MADE_UP, NO_CHALLENGE)),
    challenge.in(flows.keys())
      and (flows.get(challenge).server == "evil" or flows.get(challenge).browser == "attacker"),
  }

  /// The user started this flow at the honest server.
  def isOwnRequest(user: str, challenge: str): bool =
    challenge.in(flows.keys()) and flows.get(challenge) == { browser: user, server: "honest" }

  /// The victim agrees on the page of the server.
  def victimAgrees(challenge: str): bool = or {
    isOwnRequest("victim", challenge),
    not(ATTENTIVE) and FLOWS.exists(f => isOwnRequest("victim", f)),
  }

  /// The honest server gets a request from the browser of a user, and issues a code.
  action authorize(user: str, challenge: str): bool = all {
    isOwnRequest(user, challenge) or attackerCanAsk(challenge),
    PKCE implies (PKCE_OPTIONAL or challenge != NO_CHALLENGE),

    //goint:mutant the victim agrees to a request that the client made for somebody else
    //@model code_flow_leak
    //@breaks victimIsSafe
    //@- (CONSENT and user == "victim") implies victimAgrees(challenge)
    //@+ (CONSENT and user == "victim") implies challenge.in(flows.keys())
    (CONSENT and user == "victim") implies victimAgrees(challenge),
    val code = { user: user, challenge: challenge }
    all {
      not(code.in(issued)),
      issued' = issued.union(Set(code)),
      knownCodes' = if (LEAK or user == "attacker") knownCodes.union(Set(code)) else knownCodes,
    },
    flows' = flows, redeemed' = redeemed, tokens' = tokens,
    knownVerifiers' = knownVerifiers, reused' = reused,
  }

  def verifies(code: Code, verifier: str): bool =
    PKCE implies (code.challenge == verifier or (PKCE_OPTIONAL and code.challenge == NO_CHALLENGE))

  /// The token endpoint of the honest server accepts the code.
  def accepts(code: Code, verifier: str): bool = and {
    verifies(code, verifier),

    //goint:mutant a code works more than once
    //@model code_flow_design
    //@breaks codeWorksOnce
    //@- not(code.in(redeemed))
    //@+ true
    not(code.in(redeemed)),
  }

  /// The honest server exchanges a code for a token.
  action exchange(holder: str, code: Code): bool = all {
    redeemed' = redeemed.union(Set(code)),
    tokens' = tokens.union(Set({ holder: holder, code: code })),
    reused' = if (code.in(redeemed)) reused.union(Set(code)) else reused,
  }

  action noExchange = all { redeemed' = redeemed, tokens' = tokens, reused' = reused }

  /// The honest server sent this response itself. If the flow is at the evil server, that
  /// server chose the challenge, and sent the browser on to the honest one.
  def isGenuine(flow: str, code: Code, iss: str): bool = and {
    iss == "honest",
    code.user == flows.get(flow).browser,
    code.challenge == flow or (flows.get(flow).server == "evil" and attackerCanAsk(code.challenge)),
  }

  /// The client gets a response in a flow, and sends the code to the server of the flow.
  action respond(flow: str, code: Code, iss: str): bool = all {
    flow.in(flows.keys()),
    isGenuine(flow, code, iss) or code.in(knownCodes),
    val server = flows.get(flow).server
    all {
      //goint:mutant the client accepts the name of any server that it knows
      //@model code_flow_design
      //@breaks victimIsSafe
      //@- ISS implies iss == server
      //@+ ISS implies iss.in(SERVERS)
      ISS implies iss == server,
      if (server == "evil") all {
        knownCodes' = knownCodes.union(Set(code)),
        knownVerifiers' = knownVerifiers.union(Set(flow)),
        noExchange,
      } else all {
        accepts(code, flow),
        exchange(flows.get(flow).browser, code),
        knownCodes' = knownCodes, knownVerifiers' = knownVerifiers,
      },
    },
    flows' = flows, issued' = issued,
  }

  /// The attacker sends a code to the honest server itself.
  action steal(code: Code, verifier: str): bool = all {
    code.in(knownCodes),
    accepts(code, verifier),
    exchange("attacker", code),
    flows' = flows, issued' = issued, knownCodes' = knownCodes, knownVerifiers' = knownVerifiers,
  }

  action step = any {
    {
      nondet flow = FLOWS.oneOf()
      nondet browser = PEOPLE.oneOf()
      nondet server = SERVERS.oneOf()
      start(flow, browser, server)
    },
    {
      nondet user = PEOPLE.oneOf()
      nondet challenge = FLOWS.union(Set(MADE_UP, NO_CHALLENGE)).oneOf()
      authorize(user, challenge)
    },
    {
      nondet flow = FLOWS.oneOf()
      nondet code = issued.oneOf()
      nondet iss = SERVERS.oneOf()
      respond(flow, code, iss)
    },
    {
      nondet code = knownCodes.oneOf()
      nondet verifier = knownVerifiers.oneOf()
      steal(code, verifier)
    },
  }

  /// The attacker gets no access to the account of the victim.
  invariant victimIsSafe =
    tokens.forall(t => t.holder == "attacker" implies t.code.user != "victim")
  /// The victim does not work in the account of the attacker without noticing.
  invariant noForeignAccount =
    tokens.forall(t => t.holder == "victim" implies t.code.user != "attacker")
  /// RFC 6749, 4.1.2.
  invariant codeWorksOnce = reused == Set()

  /// The checks above would also hold if nobody could sign in.
  observation victimSignsIn = { holder: "victim", code: { user: "victim", challenge: "flow1" } }.in(tokens)
  observation bothSignIn = PEOPLE.forall(p => tokens.exists(t => t.holder == p and t.code.user == p))
  observation evilServerGetsVerifier = knownVerifiers.exists(v => v != MADE_UP)
}

/// Nobody else can read the responses. The invariants then hold even if the server does not ask.
/// OAuth 2.1, 7.3.1 still wants it to ask, unless it can be sure who the client is.
module code_flow_design {
  import code_flow(PKCE = true, PKCE_OPTIONAL = false, ISS = true, LEAK = false, CONSENT = false, ATTENTIVE = true).*
}
/// Others can read the responses. Even with PKCE, this needs a victim who recognizes each
/// request of the attacker.
module code_flow_leak {
  import code_flow(PKCE = true, PKCE_OPTIONAL = false, ISS = true, LEAK = true, CONSENT = true, ATTENTIVE = true).*
}
/// The victim is signing in, and agrees to the request of the attacker by mistake. So the
/// responses still need protection. This is the limitation of RFC 9700, 4.5.4.
module code_flow_leak_mistaken {
  import code_flow(PKCE = true, PKCE_OPTIONAL = false, ISS = true, LEAK = true, CONSENT = true, ATTENTIVE = false).*
}
/// The attacker sends the victim to the server with a challenge of its own, reads the code,
/// and has the verifier.
module code_flow_leak_silent {
  import code_flow(PKCE = true, PKCE_OPTIONAL = false, ISS = true, LEAK = true, CONSENT = false, ATTENTIVE = true).*
}
/// Without `iss`, the client does not see which server sent the response. It takes the code of
/// the honest server to the evil one. This is the mix-up attack of RFC 9700, 4.4.
module code_flow_no_iss {
  import code_flow(PKCE = true, PKCE_OPTIONAL = false, ISS = false, LEAK = false, CONSENT = false, ATTENTIVE = true).*
}
/// Without PKCE, a forged response signs the victim in to the account of the attacker. This is
/// the request forgery of RFC 9700, 4.7.
module code_flow_no_pkce {
  import code_flow(PKCE = false, PKCE_OPTIONAL = false, ISS = true, LEAK = false, CONSENT = false, ATTENTIVE = true).*
}
/// If the responses can also be read, the code is enough to get in.
module code_flow_no_pkce_leak {
  import code_flow(PKCE = false, PKCE_OPTIONAL = false, ISS = true, LEAK = true, CONSENT = true, ATTENTIVE = true).*
}
/// The attacker leaves the challenge out of its own request, and the code works with every verifier.
/// So PKCE in the client is not enough. This is the downgrade attack of RFC 9700, 4.8.
module code_flow_pkce_optional {
  import code_flow(PKCE = true, PKCE_OPTIONAL = true, ISS = true, LEAK = false, CONSENT = false, ATTENTIVE = true).*
}
