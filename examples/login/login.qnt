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

    //goint:mutant a code works again
    //@breaks codeWorksOnce
    //@- if (code.state == Used) { answer: Refused("used"), code: code }
    //@+ if (false) { answer: Refused("used"), code: code }
    if (code.state == Used) { answer: Refused("used"), code: code }
    else if (code.state == Expired) { answer: Refused("expired"), code: code }

    //goint:mutant a code never locks
    //@breaks fewGuesses
    //@- code.wrong >= MAX_WRONG
    //@+ code.wrong > MAX_WRONG
    else if (code.wrong >= MAX_WRONG) { answer: Refused("locked"), code: code }
    else if (not(right)) { answer: Refused("wrong"), code: { ...code, wrong: code.wrong + 1 } }
    else { answer: SignedIn, code: { ...code, state: Used } }
}

/// Every order of the steps, with up to two codes. The histories for a test of the whole server are runs of it, too.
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

  // ANCHOR: enter
  /// Somebody enters the last code, the one before it, or a guess.
  action enter(what: str): bool = {
    val d = decide(code, what == "last")
    //goint:answer d.answer
    all {
      what == "old" implies sent > 1,
      code' = d.code, sent' = sent,
      uses' = uses + if (d.answer == SignedIn) 1 else 0,
    }
  }
  // ANCHOR_END: enter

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
