/// Signing in with a code that comes by mail.
///
/// A person asks for a code, and enters it. A code works once and for a limited time. After some wrong entries, it does not work any more, so that nobody can try all codes. A new
/// code replaces the old one.
module login {
  /// So many wrong entries lock a code.
  pure val MAX_WRONG = 3

  type State = Open | Used | Expired
  type Code = { state: State, wrong: int }
  type Answer = SignedIn | Refused(str)

  /// What the server does with an entry. right says whether it is the code.
  pure def decide(code: Code, right: bool): { answer: Answer, code: Code } =
    if (code.state == Used) { answer: Refused("used"), code: code }
    else if (code.state == Expired) { answer: Refused("expired"), code: code }
    else if (code.wrong >= MAX_WRONG) { answer: Refused("locked"), code: code }
    else if (not(right)) { answer: Refused("wrong"), code: { ...code, wrong: code.wrong + 1 } }
    else { answer: SignedIn, code: { ...code, state: Used } }
}

/// Every order of the steps, with up to two codes.
module login_design {
  import login.*

  /// The last code that the server sent, and how many it sent.
  var code: Code
  var sent: int
  /// A ghost: how often the last code signed somebody in.
  var uses: int

  val NEW = { state: Open, wrong: 0 }

  action init = all { code' = NEW, sent' = 1, uses' = 0 }

  action send = all { sent < 2, code' = NEW, sent' = sent + 1, uses' = 0 }

  action expire = all { code.state == Open, code' = { ...code, state: Expired }, sent' = sent, uses' = uses }

  /// Somebody enters the last code, the one before it, or a guess.
  action enter(what: str): bool = {
    val d = decide(code, what == "last")
    all {
      what == "old" implies sent > 1,
      code' = d.code, sent' = sent,
      uses' = uses + if (d.answer == SignedIn) 1 else 0,
    }
  }

  action step = any {
    send,
    expire,
    nondet what = Set("last", "old", "guess").oneOf()
    enter(what),
  }

  invariant codeWorksOnce = uses <= 1
  invariant fewGuesses = code.wrong <= MAX_WRONG
  observation signsIn = uses == 1
  observation locks = code.wrong == MAX_WRONG
}

/// Every entry in every state of a code, for a test of the function that decides.
module login_cases {
  import login.*

  pure val cases =
    tuples(Set(Open, Used, Expired), 0.to(MAX_WRONG), Set(true, false)).map(((s, n, right)) => {
      val code = { state: s, wrong: n }
      { code: code, right: right, want: decide(code, right) }
    })
}

/// Runs of the design, for a test of the whole server.
module login_histories {
  import login.*
  import login_design.*

  /// The last step, and the answer to an entry.
  var did: { step: str, answer: str }
  /// The histories have a step for each value of this.
  var kind: { step: str, code: Code }

  action does(name: str, answer: str): bool = all {
    did' = { step: name, answer: answer },
    kind' = { step: name, code: code },
  }

  val NO_ENTRY = ""

  def says(what: str): str = match decide(code, what == "last").answer {
    | SignedIn => "signed in"
    | Refused(why) => why
  }

  action historyInit = all { init, did' = { step: "init", answer: NO_ENTRY }, kind' = { step: "init", code: NEW } }

  action historyStep = any {
    all { send, does("send", NO_ENTRY) },
    all { expire, does("expire", NO_ENTRY) },
    nondet what = Set("last", "old", "guess").oneOf()
    all { enter(what), does(what, says(what)) },
  }
}
