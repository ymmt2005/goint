// The transactions of TiKV, with one action for each call of its storage engine.
//
// Derived from DistributedTransaction/DistributedTransaction.tla of https://github.com/pingcap/tla-plus (by PingCAP, Apache License 2.0). It is changed:
// - It is written in Quint. The keys that a client waits for are one set, since it never waits for two kinds of answers. The data and the responses are left out: they were only there for the invariants.
// - The server does what the storage engine of the mock of TiKV in https://github.com/tikv/client-go does. "In the source" marks the places where the model of PingCAP does something else.
// - A transaction hears of a deadlock, as with the engine. The source has no deadlocks.
// - Two slips are repaired: there, only a client that waits for pessimistic locks looks after the locks of others, and a client never tries again to commit, since a stage is misspelled.
module tikv {
  type Client = { pessimistic: bool, reads: Set[str], writes: Set[str], primary: str }

  const KEYS: Set[str]
  // An optimistic client reads its keys, and then writes. A pessimistic one locks what it writes, and reads it at the same time, so its reads are empty.
  const CLIENTS: str -> Client
  // The clients remember what they have read. No step looks at it, only the invariant about snapshots, so it is false in the settings for tests.
  const REMEMBER: bool

  type Stage = Idle | Reading | Locking | Prewriting | Committing
  // Times are 0 if there is none. waits has the keys whose answers are missing.
  type State = { stage: Stage, start: int, forUpdate: int, commit: int, waits: Set[str], seen: str -> int }

  type Kind = Read | Lock | Prewrite | Commit | Check | Resolve
  // start is the transaction that the request is about. forUpdate is 0 for an optimistic one. commit is 0 if Resolve rolls back.
  // caller and pessimistic are only for Check: when the one who asks started, and whether it met a pessimistic lock.
  type Request = { kind: Kind, start: int, primary: str, key: str, forUpdate: int, commit: int, caller: int, pessimistic: bool }

  type LockKind = Pessimistic | Prewritten
  // The transaction cannot commit before minCommit. It is 0 if there is no such limit. In the source, only a check sets one.
  type KeyLock = { kind: LockKind, start: int, primary: str, forUpdate: int, minCommit: int }

  type RecordKind = Put | Rollback
  // time is that of the commit, or start for a rollback.
  type Record = { kind: RecordKind, start: int, time: int }

  // What the server answers, if the state after the step does not say it. The details are in the state: which lock it was, and what the newest record is.
  type Answer =
    | Nothing                // The client did the step, not the server.
    | Done
    | Value(int)             // The time of the commit that wrote the value, or 0.
    | Locked                 // By another transaction. For a read, also by its own.
    | Deadlock
    | Conflict               // With the newest record.
    | RolledBack
    | NoPessimisticLock
    | TooEarly               // Before minCommit.
    | NotFound
    // The answers to Check: the time of the commit, the lock is not old enough, it was taken away in one of two ways, or there was none.
    | Committed(int)
    | Alive
    | Expired
    | ExpiredPessimistic
    | WasRolledBack
    | NowRolledBack
    | NothingToDo

  // The time that a client gets next.
  var now: int
  var clients: str -> State
  // Every request that was ever sent. The server can get it at any time, also twice, or never.
  var requests: Set[Request]
  // The keys with a lock.
  var locks: str -> KeyLock
  var records: str -> Set[Record]
  // The engine remembers who waited for whom, to find deadlocks. It has the starts of both.
  var waitsFor: Set[{ waiter: int, holder: int }]
  var answer: Answer

  pure def higher(a: int, b: int): int = if (a > b) a else b
  pure def highest(s: Set[int]): int = s.fold(0, higher)

  pure val EMPTY: Request = { kind: Read, start: 0, primary: "", key: "", forUpdate: 0, commit: 0, caller: 0, pessimistic: false }

  // What the newest record says. A rollback counts, too, also that of another transaction. In the source, only commits count for a pessimistic lock.
  pure def newest(rs: Set[Record]): int = rs.map(r => r.time).highest()
  // The commit that a reader at a time can see.
  pure def readable(rs: Set[Record], time: int): int = rs.filter(r => r.kind == Put and r.time <= time).map(r => r.time).highest()
  pure def isRolledBack(rs: Set[Record], start: int): bool = rs.contains({ kind: Rollback, start: start, time: start })
  // The time of the commit of a transaction, or 0.
  pure def commitOf(rs: Set[Record], start: int): int = rs.filter(r => r.kind == Put and r.start == start).map(r => r.time).highest()
  pure def withPut(rs: Set[Record], start: int, commit: int): Set[Record] = rs.union(Set({ kind: Put, start: start, time: commit }))
  // The engine keeps all rollbacks. In the source, a new one replaces older ones, except for those on the primary key of a pessimistic transaction that still had its lock there.
  pure def withRollback(rs: Set[Record], start: int): Set[Record] = rs.union(Set({ kind: Rollback, start: start, time: start }))

  // Whether a transaction waits for another one, maybe through others.
  pure def waitsForOther(edges: Set[{ waiter: int, holder: int }], from: int, other: int): bool = {
    val reached = 1.to(CLIENTS.keys().size()).fold(Set(from), (s, _) => s.union(edges.filter(e => e.waiter.in(s)).map(e => e.holder)))
    from != other and other.in(reached)
  }

  def isLocked(key: str): bool = key.in(locks.keys())
  // Whether the transaction of a request has the lock of a key, or another one.
  def mine(r: Request, key: str): bool = isLocked(key) and locks.get(key).start == r.start
  def others(r: Request, key: str): bool = isLocked(key) and locks.get(key).start != r.start
  pure def without(ls: str -> KeyLock, key: str): str -> KeyLock = ls.keys().exclude(Set(key)).mapBy(k => ls.get(k))

  // Whether client c waits for the answer to a request.
  def awaits(c: str, r: Request): bool = {
    val s = clients.get(c)
    s.start == r.start and match r.kind {
      | Read => s.stage == Reading and r.key.in(s.waits)
      | Lock => s.stage == Locking and r.key.in(s.waits)
      | Prewrite => s.stage == Prewriting and r.key.in(s.waits)
      | Commit => s.stage == Committing
      | _ => false
    }
  }

  // The client that hears the answer, if somebody does.
  def got(c: str, r: Request, value: int): str -> State = {
    val s = clients.get(c)
    clients.set(c, { ...s, waits: s.waits.exclude(Set(r.key)), seen: if (REMEMBER and value >= 0) s.seen.put(r.key, value) else s.seen })
  }

  // A client that meets a lock asks at the primary key what became of that transaction. If it wants a pessimistic lock itself, it does not say when it started.
  def checkFor(r: Request): Request = {
    val l = locks.get(r.key)
    { ...EMPTY, kind: Check, start: l.start, primary: l.primary, key: l.primary, caller: if (r.kind == Lock) 0 else r.start, pessimistic: l.kind == Pessimistic }
  }

  // Steps of the clients. A client that never goes on has crashed.

  action begin(c: str): bool = {
    val how = CLIENTS.get(c)
    val wanted = if (how.pessimistic) how.writes else how.reads
    val one = { ...EMPTY, kind: if (how.pessimistic) Lock else Read, start: now, primary: how.primary, forUpdate: if (how.pessimistic) now else 0 }
    all {
      clients.get(c).stage == Idle,
      now' = now + 1,
      clients' = clients.setBy(c, s => { ...s, stage: if (how.pessimistic) Locking else Reading, start: now, forUpdate: one.forUpdate, waits: wanted }),
      requests' = requests.union(wanted.map(k => { ...one, key: k })),
      answer' = Nothing, locks' = locks, records' = records, waitsFor' = waitsFor,
    }
  }

  action sendPrewrites(c: str): bool = {
    val how = CLIENTS.get(c)
    val s = clients.get(c)
    all {
      s.stage == (if (how.pessimistic) Locking else Reading), s.waits == Set(),
      now' = now,
      clients' = clients.set(c, { ...s, stage: Prewriting, waits: how.writes }),
      requests' = requests.union(how.writes.map(k => { ...EMPTY, kind: Prewrite, start: s.start, primary: how.primary, key: k, forUpdate: s.forUpdate })),
      answer' = Nothing, locks' = locks, records' = records, waitsFor' = waitsFor,
    }
  }

  // The client only commits the primary key. Whoever meets a lock on another one does the rest.
  def commitAt(c: str, time: int): Request = { ...EMPTY, kind: Commit, start: clients.get(c).start, primary: CLIENTS.get(c).primary, key: CLIENTS.get(c).primary, commit: time }

  action sendCommit(c: str): bool = {
    val s = clients.get(c)
    all {
      s.stage == Prewriting, s.waits == Set(),
      now' = now + 1,
      clients' = clients.set(c, { ...s, stage: Committing, commit: now }),
      requests' = requests.union(Set(commitAt(c, now))),
      answer' = Nothing, locks' = locks, records' = records, waitsFor' = waitsFor,
    }
  }

  // Steps of the server. heardBy is the client that acts on the answer, or "" if the answer gets lost or nobody waits for it.

  action unheard(): bool = all { now' = now, clients' = clients, requests' = requests }

  action hearLock(r: Request, c: str): bool = all { now' = now, clients' = clients, requests' = requests.union(Set(checkFor(r))) }

  action read(r: Request, heardBy: str): bool = {
    // A pessimistic lock does not stop readers, since its transaction gets the time of its commit later. In the source, a lock that is younger than the reader stops it, and one of its own does not.
    val blocked = isLocked(r.key) and locks.get(r.key).kind == Prewritten and locks.get(r.key).start <= r.start
    val value = records.get(r.key).readable(r.start)
    all {
      r.kind == Read,
      if (heardBy == "") unheard
      else all {
        awaits(heardBy, r),
        if (blocked) hearLock(r, heardBy) else all { now' = now, clients' = got(heardBy, r, value), requests' = requests },
      },
      answer' = if (blocked) Locked else Value(value),
      locks' = locks, records' = records, waitsFor' = waitsFor,
    }
  }

  // In the source, a transaction that has the lock already always gets it again, one that is rolled back hears that before a conflict, and one that has committed the key gets no answer.
  action lock(r: Request, heardBy: str): bool = {
    val rs = records.get(r.key)
    // The engine does not register who waits if that makes a deadlock.
    val deadlock = others(r, r.key) and waitsFor.waitsForOther(locks.get(r.key).start, r.start)
    val conflict = not(others(r, r.key)) and rs.newest() > r.forUpdate
    val rolledBack = not(others(r, r.key)) and not(conflict) and rs.isRolledBack(r.start)
    val ok = not(others(r, r.key)) and not(conflict) and not(rolledBack)
    val prewritten = mine(r, r.key) and locks.get(r.key).kind == Prewritten
    val fresh = not(isLocked(r.key)) or (not(prewritten) and locks.get(r.key).forUpdate < r.forUpdate)
    all {
      r.kind == Lock,
      // The model leaves one call out, since the engine's answer looks like a mistake: a lock request that comes once more after the prewrite of the key.
      // The engine turns the lock back into a pessimistic one, and a commit then deletes the key. In the source, the lock stays as it is. TiKV refuses the request.
      not(ok and prewritten),
      if (heardBy == "") unheard
      else all {
        awaits(heardBy, r), not(deadlock), not(rolledBack),
        if (others(r, r.key)) hearLock(r, heardBy)
        else if (conflict) all {
          // It tries again with a new time, if it has not done so yet.
          rs.newest() > clients.get(heardBy).forUpdate,
          now' = now + 1,
          clients' = clients.setBy(heardBy, s => { ...s, forUpdate: now }),
          requests' = requests.union(Set({ ...r, forUpdate: now })),
        }
        else all {
          clients.get(heardBy).forUpdate == r.forUpdate,
          now' = now, clients' = got(heardBy, r, rs.readable(r.forUpdate)), requests' = requests,
        },
      },
      answer' = if (deadlock) Deadlock else if (others(r, r.key)) Locked else if (conflict) Conflict else if (rolledBack) RolledBack else Value(rs.readable(r.forUpdate)),
      locks' = if (ok and fresh) locks.put(r.key, { kind: Pessimistic, start: r.start, primary: r.primary, forUpdate: r.forUpdate, minCommit: r.forUpdate + 1 }) else locks,
      records' = records,
      waitsFor' = if (others(r, r.key) and not(deadlock)) waitsFor.union(Set({ waiter: r.start, holder: locks.get(r.key).start })) else waitsFor,
    }
  }

  action prewrite(r: Request, heardBy: str): bool = {
    val rs = records.get(r.key)
    val pessimistic = r.forUpdate > 0
    val again = mine(r, r.key) and locks.get(r.key).kind == Prewritten
    // In the source, a pessimistic transaction can also prewrite without its lock if nothing is newer, since TiKV has a mode that can lose locks. The engine has not.
    val noLock = pessimistic and not(isLocked(r.key))
    // A repeated prewrite succeeds again. In the source, that of a pessimistic transaction is refused. After its commit, an optimistic one meets its own record as a conflict. In the source, nothing happens then.
    val conflict = not(pessimistic) and not(isLocked(r.key)) and rs.newest() > r.start
    val rolledBack = not(pessimistic) and not(isLocked(r.key)) and not(conflict) and rs.isRolledBack(r.start)
    val ok = not(others(r, r.key)) and not(noLock) and not(conflict) and not(rolledBack)
    val before = if (mine(r, r.key)) locks.get(r.key).minCommit else 0
    // Only the primary key has the limit, since a check only looks there.
    val minCommit = if (r.key == r.primary) higher(before, higher(r.start, r.forUpdate) + 1) else 0
    all {
      r.kind == Prewrite,
      // It leaves out another one, too: the prewrite of a key with a pessimistic lock and a record that is newer than the transaction. The engine finds a conflict, although the lock was given for a later time.
      // In the source and in TiKV, it succeeds. So with the engine, a pessimistic client that had to lock again can never commit.
      not(pessimistic and ok and not(again) and rs.newest() > r.start),
      if (heardBy == "") unheard
      else all {
        awaits(heardBy, r),
        // A pessimistic transaction that has lost a lock is at its end.
        ok or (others(r, r.key) and not(pessimistic)),
        if (ok) all { now' = now, clients' = got(heardBy, r, -1), requests' = requests } else hearLock(r, heardBy),
      },
      answer' = if (others(r, r.key)) Locked else if (noLock) NoPessimisticLock else if (conflict) Conflict else if (rolledBack) RolledBack else Done,
      locks' = if (ok and not(again)) locks.put(r.key, { kind: Prewritten, start: r.start, primary: r.primary, forUpdate: 0, minCommit: minCommit }) else locks,
      records' = records, waitsFor' = waitsFor,
    }
  }

  action commit(r: Request, heardBy: str): bool = {
    val prewritten = mine(r, r.key) and locks.get(r.key).kind == Prewritten
    val early = prewritten and r.commit < locks.get(r.key).minCommit
    val ok = prewritten and not(early)
    all {
      r.kind == Commit,
      if (heardBy == "") unheard
      else all {
        awaits(heardBy, r), early, clients.get(heardBy).commit < locks.get(r.key).minCommit,
        now' = now + 1,
        clients' = clients.setBy(heardBy, s => { ...s, commit: now }),
        requests' = requests.union(Set({ ...r, commit: now })),
      },
      answer' = if (early) TooEarly else if (ok or records.get(r.key).commitOf(r.start) > 0) Done else NotFound,
      locks' = if (ok) locks.without(r.key) else locks,
      records' = if (ok) records.setBy(r.key, rs => rs.withPut(r.start, r.commit)) else records,
      // The engine forgets for whom this transaction waited, also if it refuses.
      waitsFor' = waitsFor.filter(e => e.waiter != r.start),
    }
  }

  // Somebody asks what became of a transaction. The request does not say whether the lock is old enough, so expired does. Only then, the server takes it away. Otherwise, a reader makes it commit later.
  action check(r: Request, expired: bool): bool = {
    val rs = records.get(r.key)
    val committed = rs.commitOf(r.start)
    val gone = { ...EMPTY, kind: Resolve, start: r.start, primary: r.primary }
    all {
      r.kind == Check,
      // Without a lock, the source takes the transaction as expired.
      expired or mine(r, r.key),
      if (mine(r, r.key) and not(expired)) all {
        locks' = locks.setBy(r.key, l => { ...l, minCommit: if (l.minCommit > 0) higher(l.minCommit, r.caller + 1) else 0 }),
        records' = records, requests' = requests, answer' = Alive,
      }
      else if (mine(r, r.key) and locks.get(r.key).kind == Pessimistic and r.pessimistic) all {
        locks' = locks.without(r.key), records' = records, requests' = requests, answer' = ExpiredPessimistic,
      }
      else if (mine(r, r.key)) all {
        locks' = locks.without(r.key), records' = records.set(r.key, rs.withRollback(r.start)), requests' = requests.union(Set(gone)), answer' = Expired,
      }
      else if (committed > 0) all {
        locks' = locks, records' = records, requests' = requests.union(Set({ ...gone, commit: committed })), answer' = Committed(committed),
      }
      else if (r.pessimistic) all {
        locks' = locks, records' = records, requests' = requests, answer' = if (rs.isRolledBack(r.start)) WasRolledBack else NothingToDo,
      }
      else all {
        locks' = locks, records' = records.set(r.key, rs.withRollback(r.start)), requests' = requests.union(Set(gone)),
        answer' = if (rs.isRolledBack(r.start)) WasRolledBack else NowRolledBack,
      },
      now' = now, clients' = clients, waitsFor' = waitsFor,
    }
  }

  // Each key is in a region of its own, and somebody ends the transaction there. If it has no lock there, nothing happens.
  action resolve(r: Request, key: str): bool = {
    val ok = mine(r, key)
    all {
      r.kind == Resolve,
      locks' = if (ok) locks.without(key) else locks,
      records' = if (ok) records.setBy(key, rs => if (r.commit > 0) rs.withPut(r.start, r.commit) else rs.withRollback(r.start)) else records,
      answer' = Done,
      now' = now, clients' = clients, requests' = requests, waitsFor' = waitsFor,
    }
  }

  action init: bool = all {
    now' = 1,
    clients' = CLIENTS.keys().mapBy(_ => { stage: Idle, start: 0, forUpdate: 0, commit: 0, waits: Set(), seen: Map() }),
    requests' = Set(),
    locks' = Map(),
    records' = KEYS.mapBy(_ => Set()),
    waitsFor' = Set(),
    answer' = Nothing,
  }

  action step: bool = any {
    { nondet c = CLIENTS.keys().oneOf() any { begin(c), sendPrewrites(c), sendCommit(c) } },
    { nondet r = requests.oneOf() nondet heardBy = CLIENTS.keys().union(Set("")).oneOf() any { read(r, heardBy), lock(r, heardBy), prewrite(r, heardBy), commit(r, heardBy) } },
    { nondet r = requests.oneOf() nondet expired = Set(true, false).oneOf() check(r, expired) },
    { nondet r = requests.oneOf() nondet key = KEYS.oneOf() resolve(r, key) },
  }

  // The invariants of the source. Those about responses are now about the records that lead to them.

  def isCommitted(key: str, start: int): bool = records.get(key).commitOf(start) > 0

  // Somebody who commits hears that it is done or that it failed, and never both: once the lock is gone, there is a record, and only one.
  invariant commitOrAbort = requests.filter(r => r.kind == Commit).forall(r =>
    mine(r, r.key) or isCommitted(r.key, r.start) or records.get(r.key).isRolledBack(r.start))
  // If the primary key is committed, each other key is committed or still has its lock. Otherwise, no key is committed.
  invariant commitConsistency = CLIENTS.keys().forall(c => {
    val s = clients.get(c)
    val how = CLIENTS.get(c)
    if (s.start > 0 and isCommitted(how.primary, s.start)) how.writes.forall(k => (isLocked(k) and locks.get(k).start == s.start) != isCommitted(k, s.start))
    else KEYS.forall(k => not(isCommitted(k, s.start)))
  })
  invariant writeConsistency = KEYS.forall(k => records.get(k).forall(r => if (r.kind == Put) r.time > r.start else r.time == r.start))
  invariant uniqueLockOrWrite = locks.keys().forall(k => records.get(k).forall(r => r.start != locks.get(k).start))
  invariant uniqueWrite = KEYS.forall(k => records.get(k).forall(a => records.get(k).forall(b => a.start == b.start implies a == b)))
  invariant timesConsistency = requests.forall(r => r.start < now and r.commit < now and r.forUpdate < now)
  // The engine does not look whether it commits a pessimistic lock, which would delete the key. It never has to, since the model leaves out the lock request after a prewrite.
  invariant commitsPrewritten = requests.filter(r => r.kind == Commit or (r.kind == Resolve and r.commit > 0)).forall(r =>
    KEYS.forall(k => mine(r, k) implies locks.get(k).kind == Prewritten))
  // What an optimistic client has read is what its snapshot has now, and what a pessimistic one has read is the newest value before its commit. Without REMEMBER, it says nothing.
  invariant snapshotIsolation = CLIENTS.keys().forall(c => {
    val s = clients.get(c)
    s.seen.keys().forall(k =>
      if (not(CLIENTS.get(c).pessimistic)) s.seen.get(k) == records.get(k).readable(s.start)
      else isCommitted(CLIENTS.get(c).primary, s.start) implies s.seen.get(k) == records.get(k).readable(s.forUpdate))
  })
  // This one is not in the source: nobody writes over a commit that came after the snapshot of an optimistic client, or after the last lock of a pessimistic one.
  invariant noLostUpdate = CLIENTS.keys().forall(c => {
    val s = clients.get(c)
    CLIENTS.get(c).writes.forall(k => {
      val commit = records.get(k).commitOf(s.start)
      commit == 0 or records.get(k).filter(r => r.kind == Put and r.time < commit).forall(r => r.time <= higher(s.start, s.forUpdate))
    })
  })
}

// Who does what. Test1, Test3 and Test4 are settings of the source.
module settings {
  type Role = { pessimistic: bool, reads: Set[str], writes: Set[str], primary: str }
  pure def pessimistic(primary: str, writes: Set[str]): Role = { pessimistic: true, reads: Set(), writes: writes, primary: primary }
  pure def optimistic(primary: str, reads: Set[str], writes: Set[str]): Role = { pessimistic: false, reads: reads, writes: writes, primary: primary }
  pure val K1 = Set("k1")
  pure val K12 = Set("k1", "k2")

  pure val Test1 = Map("c1" -> pessimistic("k1", K12), "c2" -> pessimistic("k1", K1), "c3" -> optimistic("k2", K12, K12))
  pure val Test3 = Map("c1" -> pessimistic("k1", K12), "c2" -> optimistic("k1", K12, K12))
  pure val Test4 = Map("c1" -> pessimistic("k1", K1), "c2" -> optimistic("k1", K1, K1))
  // Like Test1, but the optimistic client reads one key and writes the other.
  pure val Mixed = Map("c1" -> pessimistic("k1", K12), "c2" -> pessimistic("k1", K1), "c3" -> optimistic("k2", K1, Set("k2")))
}

module test1 { import settings.* import tikv(KEYS = K12, CLIENTS = Test1, REMEMBER = false).* action historyInit = init action historyStep = step }
module test4 { import settings.* import tikv(KEYS = K1, CLIENTS = Test4, REMEMBER = false).* action historyInit = init action historyStep = step }
module mixed { import settings.* import tikv(KEYS = K12, CLIENTS = Mixed, REMEMBER = false).* action historyInit = init action historyStep = step }
// This one is for the invariants: it checks what the clients have read.
module remember { import settings.* import tikv(KEYS = K12, CLIENTS = Test3, REMEMBER = true).* action historyInit = init action historyStep = step }
