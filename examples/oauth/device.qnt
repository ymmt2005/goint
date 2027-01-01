/// The device authorization grant with an attacker.
///
/// A device without a browser, such as a TV or a command line, shows a user code. A person
/// enters the code on a page of the server, and decides there. Meanwhile, the device asks
/// the server for a token again and again.
///
/// The attacker can:
///   - start a request on a device of its own, and send the victim a link with the user code in it
///   - guess the user code of the victim's device, and answer on the page for it
///
/// The model ASSUMES that the victim refuses a device that it does not know, if a page asks. So
/// it shows that no token comes without that decision, and not that people decide well. RFC 10027
/// says that such a page alone is not enough, and lists other measures.
///
/// The model leaves out scopes, how often a device may ask, and refresh tokens.
///
/// RFC 8628: 3.3, 3.3.1, 3.4, 3.5, 5.1, 5.4. RFC 10027: 6.2.1.
module device {
  /// The server asks before it approves a device, also for a link with the user code in it.
  const CONFIRMS: bool

  val PEOPLE = Set("victim", "attacker")
  /// "tv-app" asked for the device codes. Another client may have seen them.
  val CLIENTS = Set("tv-app", "other-app")

  /// The state of a device code. A person is the one who approved it.
  type Phase = Idle | Waiting | Approved(str) | Denied | Expired | Redeemed(str)
  /// The answers of a person on the page.
  type Answer = { user: str, device: str, yes: bool }
  type Token = { device: str, user: str, client: str }

  /// Each person has one device, which makes one request.
  var phases: str -> Phase
  /// Who saw the page that asks about a device.
  var pages: Set[(str, str)]
  var tokens: List[Token]
  /// Ghosts: the answers that the server accepted, and the devices whose code expired.
  var answers: Set[Answer]
  var expired: Set[str]

  action init = all {
    phases' = PEOPLE.mapBy(_ => Idle), pages' = Set(), tokens' = [],
    answers' = Set(), expired' = Set(),
  }

  /// A device asks for a device code and a user code.
  action begin(device: str): bool = all {
    phases.get(device) == Idle,
    phases' = phases.set(device, Waiting),
    pages' = pages, tokens' = tokens, answers' = answers, expired' = expired,
  }

  /// A person opens the page with a user code, which it typed or got in a link.
  action open(user: str, device: str): bool = all {
    phases.get(device) == Waiting,
    if (CONFIRMS) all { pages' = pages.union(Set((user, device))), phases' = phases }
    else all { pages' = pages, phases' = phases.set(device, Approved(user)) },
    tokens' = tokens, answers' = answers, expired' = expired,
  }

  //goint:mutant another site can send the answer for a person
  //@breaks onlyAnAnswerApproves
  //@- (user, device).in(pages)
  //@+ true
  def sawPage(user: str, device: str): bool = (user, device).in(pages)

  //goint:mutant a later answer replaces the first one
  //@breaks answerIsFinal
  //@- phases.get(device) == Waiting
  //@+ phases.get(device).in(Set(Waiting, Denied))
  def isUndecided(device: str): bool = phases.get(device) == Waiting

  /// A person answers on the page.
  action answer(user: str, device: str, yes: bool): bool = all {
    sawPage(user, device),
    isUndecided(device),
    // The assumption about the victim.
    (user == "victim" and yes) implies device == "victim",
    phases' = phases.set(device, if (yes) Approved(user) else Denied),
    answers' = answers.union(Set({ user: user, device: device, yes: yes })),
    pages' = pages, tokens' = tokens, expired' = expired,
  }

  //goint:mutant any client can redeem a device code
  //@breaks deviceCodeIsBoundToClient
  //@- client == "tv-app"
  //@+ client.in(CLIENTS)
  def isRightClient(client: str): bool = client == "tv-app"

  /// A device asks for its token. While nobody approved the code, the server gives an error,
  /// and nothing changes.
  action poll(device: str, client: str): bool = all {
    isRightClient(client),
    match phases.get(device) {
      | Approved(user) => all {
          //goint:mutant a device code gives a token each time
          //@breaks deviceCodeWorksOnce
          //@- phases' = phases.set(device, Redeemed(user))
          //@+ tokens.length() < 3, phases' = phases
          phases' = phases.set(device, Redeemed(user)),
          tokens' = tokens.append({ device: device, user: user, client: client }),
        }
      | _ => all { phases' = phases, tokens' = tokens }
    },
    pages' = pages, answers' = answers, expired' = expired,
  }

  /// The lifetime of a device code ends. If it was redeemed before, that changes nothing.
  action expire(device: str): bool = all {
    match phases.get(device) {
      | Waiting => true
      | Approved(_) => true
      | _ => false
    },

    //goint:mutant an approved device code does not expire
    //@breaks expiredCodeIsUseless
    //@- phases' = phases.set(device, Expired)
    //@+ phases' = if (phases.get(device) == Waiting) phases.set(device, Expired) else phases
    phases' = phases.set(device, Expired),
    expired' = expired.union(Set(device)),
    pages' = pages, tokens' = tokens, answers' = answers,
  }

  action step = {
    nondet user = PEOPLE.oneOf()
    nondet device = PEOPLE.oneOf()
    any {
      begin(device),
      open(user, device),
      { nondet yes = Set(true, false).oneOf() answer(user, device, yes) },
      { nondet client = CLIENTS.oneOf() poll(device, client) },
      expire(device),
    }
  }

  val issued: Set[Token] = tokens.indices().map(i => tokens[i])

  /// 5.4: the attacker's device does not get into the account of the victim.
  invariant phishingFails = issued.forall(t => t.device == "attacker" implies t.user != "victim")
  /// 3.3 and 3.5: a token needs a person who saw the page and agreed there.
  invariant onlyAnAnswerApproves = issued.forall(t =>
    (t.user, t.device).in(pages) and { user: t.user, device: t.device, yes: true }.in(answers))
  /// The first answer counts. This is a choice of the model, and not a rule of RFC 8628.
  invariant answerIsFinal = PEOPLE.forall(d => answers.filter(a => a.device == d).size() <= 1)
  /// This is a choice of the model, too. Authorization codes have such a rule.
  invariant deviceCodeWorksOnce = PEOPLE.forall(d => tokens.select(t => t.device == d).length() <= 1)
  /// Only the client that asked for the device code can use it. 3.4 wants the client to name
  /// itself in each request, and the model concludes that the server compares that. It does not
  /// stop an app that uses the name of another one.
  invariant deviceCodeIsBoundToClient = issued.forall(t => t.client == "tv-app")
  /// 3.5: an expired code gives no token.
  invariant expiredCodeIsUseless = issued.forall(t => not(t.device.in(expired)))

  observation victimSignsIn = issued.exists(t => t.device == "victim" and t.user == "victim")
  observation victimRefuses = { user: "victim", device: "attacker", yes: false }.in(answers)
  /// What remains possible: an attacker who guesses the victim's user code can sign the
  /// victim's device in to its own account. 5.1 asks for codes that are hard to guess, and
  /// for a limit on the guesses.
  observation guessedCodeSignsIn = issued.exists(t => t.device == "victim" and t.user == "attacker")
}

module device_design { import device(CONFIRMS = true).* }
/// A link with the user code in it approves the device as soon as somebody opens it. 3.3.1
/// says that the server should show the code and ask, and 5.4 says why.
module device_link_approves { import device(CONFIRMS = false).* }
