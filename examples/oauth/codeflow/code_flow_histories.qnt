/// Runs of the authorization code flow, for a test of the server and the client.
///
/// The rules are in code_flow.qnt. It only has steps that succeed, since a refusal changes nothing in the design. But a server that refuses nothing would also do all of them. So this
/// module adds what the server and the client must refuse.
module code_flow_histories {
  // These are the constants of code_flow_design.
  import code_flow(PKCE = true, PKCE_OPTIONAL = false, ISS = true, LEAK = false, CONSENT = false, ATTENTIVE = true).* from "../code_flow"

  /// All reasons to refuse the last step. With only the first one, nothing would make sure that a wrong verifier ever comes with a code that has not been used. A server that never
  /// looks at the verifier could then pass.
  var why: Set[str]

  action nothingElse = all {
    flows' = flows, issued' = issued, redeemed' = redeemed, tokens' = tokens,
    knownCodes' = knownCodes, knownVerifiers' = knownVerifiers, reused' = reused,
  }

  pure def unless(ok: bool, reason: str): Set[str] = if (ok) Set() else Set(reason)

  /// Why the honest server gives no token for a code.
  def whyNoToken(code: Code, verifier: str): Set[str] =
    unless(verifies(code, verifier), "verifier").union(unless(not(code.in(redeemed)), "used"))

  /// Why the client does not send the code to the server, or gets no token for it.
  def whyNoSignIn(flow: str, code: Code, iss: str): Set[str] = {
    val server = flows.get(flow).server
    unless(iss == server, "iss").union(if (server == "honest") whyNoToken(code, flow) else Set())
  }

  /// The honest server gets a request from the browser of a user.
  action tryToAuthorize(user: str, challenge: str): bool = {
    val reasons = unless(challenge != NO_CHALLENGE, "no challenge")
    all { if (reasons == Set()) authorize(user, challenge) else nothingElse, why' = reasons }
  }

  /// The client gets a response.
  action tryToRespond(flow: str, code: Code, iss: str): bool = {
    val reasons = whyNoSignIn(flow, code, iss)
    all {
      isGenuine(flow, code, iss) or code.in(knownCodes),
      if (reasons == Set()) respond(flow, code, iss) else nothingElse,
      why' = reasons,
    }
  }

  /// The attacker sends a code to the honest server.
  action tryToSteal(code: Code, verifier: str): bool = {
    val reasons = whyNoToken(code, verifier)
    all { if (reasons == Set()) steal(code, verifier) else nothingElse, why' = reasons }
  }

  action historyInit = all { init, why' = Set() }

  action historyStep = any {
    {
      nondet flow = FLOWS.oneOf()
      nondet browser = PEOPLE.oneOf()
      nondet server = SERVERS.oneOf()
      all { start(flow, browser, server), why' = Set() }
    },
    {
      nondet user = PEOPLE.oneOf()
      nondet challenge = FLOWS.union(Set(MADE_UP, NO_CHALLENGE)).oneOf()
      tryToAuthorize(user, challenge)
    },
    {
      nondet flow = flows.keys().oneOf()
      nondet code = issued.oneOf()
      nondet iss = SERVERS.oneOf()
      tryToRespond(flow, code, iss)
    },
    {
      nondet code = knownCodes.oneOf()
      nondet verifier = knownVerifiers.oneOf()
      tryToSteal(code, verifier)
    },
  }
}
