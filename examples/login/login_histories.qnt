/// Runs of the design, for a test of the whole server.
module login_histories {
  import login.* from "./login"
  import login_design.* from "./login"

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
