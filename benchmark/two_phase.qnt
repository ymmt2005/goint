/// Two-phase commit: a transaction manager and N resource managers agree to commit or to abort.
/// It has the same states as the TLA+ specification TwoPhase of "Consensus on Transaction Commit"
/// by Jim Gray and Leslie Lamport.
module two_phase {
  const N: int

  type Rm = Working | Prepared | Committed | Aborted
  type Tm = Init | Commit | Abort
  type Message = PreparedBy(int) | CommitAll | AbortAll

  val RMS = 1.to(N)

  var rms: int -> Rm
  var tm: Tm
  /// The resource managers that the transaction manager knows to be prepared.
  var known: Set[int]
  /// Every message that was ever sent. Messages can get lost, or come twice.
  var messages: Set[Message]

  action init = all {
    rms' = RMS.mapBy(_ => Working), tm' = Init, known' = Set(), messages' = Set(),
  }

  action learn(rm: int): bool = all {
    tm == Init, PreparedBy(rm).in(messages),
    known' = known.union(Set(rm)), rms' = rms, tm' = tm, messages' = messages,
  }

  action commit = all {
    tm == Init, known == RMS,
    tm' = Commit, messages' = messages.union(Set(CommitAll)), rms' = rms, known' = known,
  }

  action abort = all {
    tm == Init,
    tm' = Abort, messages' = messages.union(Set(AbortAll)), rms' = rms, known' = known,
  }

  action prepare(rm: int): bool = all {
    rms.get(rm) == Working,
    rms' = rms.set(rm, Prepared), messages' = messages.union(Set(PreparedBy(rm))),
    tm' = tm, known' = known,
  }

  action giveUp(rm: int): bool = all {
    rms.get(rm) == Working,
    rms' = rms.set(rm, Aborted), tm' = tm, known' = known, messages' = messages,
  }

  action obey(rm: int, message: Message, state: Rm): bool = all {
    message.in(messages),
    rms' = rms.set(rm, state), tm' = tm, known' = known, messages' = messages,
  }

  action step = any {
    commit,
    abort,
    {
      nondet rm = RMS.oneOf()
      any {
        learn(rm), prepare(rm), giveUp(rm),
        obey(rm, CommitAll, Committed), obey(rm, AbortAll, Aborted),
      }
    },
  }

  /// No resource manager commits while another one aborts.
  invariant consistent = not(and {
    RMS.exists(rm => rms.get(rm) == Committed), RMS.exists(rm => rms.get(rm) == Aborted),
  })
}

module two_phase_6 { import two_phase(N = 6).* }
module two_phase_7 { import two_phase(N = 7).* }
module two_phase_8 { import two_phase(N = 8).* }
