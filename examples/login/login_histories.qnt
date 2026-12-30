/// Runs of the design, for a test of the whole server.
module login_histories {
  import login.* from "./login"
  import login_design.* from "./login"

  /// What the server says to the person after an entry.
  var answer: str

  val NO_ENTRY = ""

  def says(what: str): str = match decide(code, what == "last").answer {
    | SignedIn => "signed in"
    | Refused(why) => why
  }

  action historyInit = all { init, answer' = NO_ENTRY }

  action historyStep = any {
    all { send, answer' = NO_ENTRY },
    all { expire, answer' = NO_ENTRY },
    nondet what = Set("last", "old", "guess").oneOf()
    all { enter(what), answer' = says(what) },
  }
}
