/// Runs of the authorization code flow, for a test of the server and the client.
///
/// The rules are in code_flow.qnt. It only has steps that succeed, since a refusal changes nothing in the design. But a server that refuses nothing would also do all of them. So this
/// module adds what the server and the client must refuse.
module code_flow_histories {
  // These are the constants of code_flow_design.
  import code_flow(PKCE = true, PKCE_OPTIONAL = false, ISS = true, LEAK = false, CONSENT = false, ATTENTIVE = true).* from "../code_flow"

  type Step =
    | Init
    // The client sends a browser to a server.
    | Start({ flow: str, browser: str, server: str })
    // The honest server gets a request from the browser of a user.
    | Authorize({ user: str, challenge: str })
    // The client gets a response.
    | Respond({ flow: str, code: Code, iss: str })
    // The attacker sends a code to the honest server.
    | Steal({ code: Code, verifier: str })

  /// The last step, and whether the server or the client must refuse it.
  var did: { step: Step, refused: bool }
  /// The histories have a step for each value of this.
  ///
  /// flows is a part of it, since the same step is another attack if the flow belongs to somebody else. why has all reasons to refuse the step, so that there is one for each reason
  /// alone. With only the first reason, nothing would make sure that a wrong verifier ever comes with a code that has not been used. A server that never looks at the verifier could
  /// then pass.
  var kind: { step: Step, flows: str -> Flow, why: Set[str] }

  action does(s: Step, why: Set[str]): bool = all {
    did' = { step: s, refused: why != Set() },
    kind' = { step: s, flows: flows, why: why },
  }

  action nothingElse = all {
    flows' = flows, issued' = issued, redeemed' = redeemed, tokens' = tokens,
    knownCodes' = knownCodes, knownVerifiers' = knownVerifiers, reused' = reused,
  }

  pure def unless(ok: bool, why: str): Set[str] = if (ok) Set() else Set(why)

  /// Why the honest server gives no token for a code.
  def whyNoToken(code: Code, verifier: str): Set[str] =
    unless(verifies(code, verifier), "verifier").union(unless(not(code.in(redeemed)), "used"))

  /// Why the client does not send the code to the server, or gets no token for it.
  def whyNoSignIn(flow: str, code: Code, iss: str): Set[str] = {
    val server = flows.get(flow).server
    unless(iss == server, "iss").union(if (server == "honest") whyNoToken(code, flow) else Set())
  }

  action historyInit = all { init, did' = { step: Init, refused: false }, kind' = { step: Init, flows: Map(), why: Set() } }

  action historyStep = any {
    {
      nondet flow = FLOWS.oneOf()
      nondet browser = PEOPLE.oneOf()
      nondet server = SERVERS.oneOf()
      all { start(flow, browser, server), does(Start({ flow: flow, browser: browser, server: server }), Set()) }
    },
    {
      nondet user = PEOPLE.oneOf()
      nondet challenge = FLOWS.union(Set(MADE_UP, NO_CHALLENGE)).oneOf()
      val why = unless(challenge != NO_CHALLENGE, "no challenge")
      all {
        if (why == Set()) authorize(user, challenge) else nothingElse,
        does(Authorize({ user: user, challenge: challenge }), why),
      }
    },
    {
      nondet flow = flows.keys().oneOf()
      nondet code = issued.oneOf()
      nondet iss = SERVERS.oneOf()
      val why = whyNoSignIn(flow, code, iss)
      all {
        isGenuine(flow, code, iss) or code.in(knownCodes),
        if (why == Set()) respond(flow, code, iss) else nothingElse,
        does(Respond({ flow: flow, code: code, iss: iss }), why),
      }
    },
    {
      nondet code = knownCodes.oneOf()
      nondet verifier = knownVerifiers.oneOf()
      val why = whyNoToken(code, verifier)
      all {
        if (why == Set()) steal(code, verifier) else nothingElse,
        does(Steal({ code: code, verifier: verifier }), why),
      }
    },
  }
}
