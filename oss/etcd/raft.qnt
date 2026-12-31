// The Raft library of etcd, with one action for each call of the library.
//
// Derived from tla/etcdraft.tla of https://github.com/etcd-io/raft (Copyright 2024 The etcd Authors, Apache License 2.0). It is changed:
// - It is written in Quint, without changes of the members, snapshots and heartbeats, and with bigger steps, since one call of the library does several steps of that model.
// - The network can lose messages and change their order, but does not repeat them. Two equal messages are one.
// - "In the source" marks the places where that model does something else than the library.
module raft {
  const SERVERS: Set[int]
  // Only some servers start an election, which keeps the model small.
  const CANDIDATES: Set[int]
  // The limits that keep the model finite: the highest term, the longest log, and how many messages can be on their way.
  const TERMS: int
  const LOG: int
  const MESSAGES: int

  type Role = Follower | Candidate | Leader

  // No server has the number 0.
  pure val NONE = 0

  // log has the term of each entry. yes and no are the answers to a candidate. acked is what a leader knows about the logs of the others.
  type Node = { term: int, vote: int, role: Role, lead: int, log: List[int], commit: int, yes: Set[int], no: Set[int], acked: int -> int }

  type Kind = Vote | VoteResp | App | AppResp

  // The fields have the names of the library. index and logTerm are the last entry of a candidate, or the one before the entries of a leader.
  type Message = { kind: Kind, from: int, to: int, term: int, index: int, logTerm: int, entries: List[int], commit: int, reject: bool }

  var nodes: int -> Node
  // The messages can overtake each other.
  var messages: Set[Message]

  pure def lower(a: int, b: int): int = if (a < b) a else b
  pure def higher(a: int, b: int): int = if (a > b) a else b
  pure def termAt(log: List[int], i: int): int = if (i > 0 and i <= log.length()) log[i - 1] else 0
  pure def lastTerm(log: List[int]): int = log.termAt(log.length())
  pure def majority(s: Set[int]): bool = 2 * s.size() > SERVERS.size()

  pure val EMPTY: Message = { kind: Vote, from: NONE, to: NONE, term: 0, index: 0, logTerm: 0, entries: [], commit: 0, reject: false }
  pure val NOTHING_KNOWN: int -> int = SERVERS.mapBy(_ => 0)

  // reset forgets what belongs to a role. The vote is for one term.
  pure def reset(n: Node, term: int): Node =
    { ...n, term: term, vote: if (n.term == term) n.vote else NONE, lead: NONE, yes: Set(), no: Set(), acked: NOTHING_KNOWN }

  pure def follow(n: Node, term: int, lead: int): Node = { ...n.reset(term), role: Follower, lead: lead }

  // A new leader appends an entry of its own term, since it can only commit those of older terms together with one of its own.
  pure def win(n: Node, me: int): Node = {
    val log = n.log.append(n.term)
    { ...n.reset(n.term), role: Leader, lead: me, log: log, acked: NOTHING_KNOWN.set(me, log.length()) }
  }

  type Result = { node: Node, answers: Set[Message] }

  // In the source, a server that knows the leader of the term can still give its vote to somebody else, if it has not voted.
  pure def handleVote(n: Node, me: int, m: Message): Result = {
    val free = n.vote == m.from or (n.vote == NONE and n.lead == NONE)
    val upToDate = m.logTerm > n.log.lastTerm() or (m.logTerm == n.log.lastTerm() and m.index >= n.log.length())
    val grant = free and upToDate
    {
      node: if (grant) { ...n, vote: m.from } else n,
      answers: Set({ ...EMPTY, kind: VoteResp, from: me, to: m.from, term: n.term, reject: not(grant) }),
    }
  }

  pure def handleVoteResp(n: Node, me: int, m: Message): Node =
    // Only the first answer of a server counts.
    if (n.role != Candidate or m.from.in(n.yes.union(n.no))) n
    else {
      val yes = if (m.reject) n.yes else n.yes.union(Set(m.from))
      val no = if (m.reject) n.no.union(Set(m.from)) else n.no
      if (majority(yes)) n.win(me)
      // The others are not enough any more. In the source, a candidate can give up at any time, and never has to.
      else if (not(majority(SERVERS.exclude(no)))) n.follow(n.term, NONE)
      else { ...n, yes: yes, no: no }
    }

  // appendTo puts entries after a place of a log. Those that are there already stay, with what is after them.
  pure def appendTo(log: List[int], index: int, entries: List[int]): List[int] = {
    val same = entries.indices().forall(i => log.termAt(index + 1 + i) == entries[i])
    if (same) log else log.slice(0, index).concat(entries)
  }

  pure def handleApp(before: Node, me: int, m: Message): Result = {
    val n = if (before.role == Candidate) before.follow(m.term, m.from) else { ...before, lead: m.from }
    val answer = { ...EMPTY, kind: AppResp, from: me, to: m.from, term: n.term }
    val last = m.index + m.entries.length()
    if (m.index < n.commit) { node: n, answers: Set({ ...answer, index: n.commit }) }
    else if (m.index <= n.log.length() and n.log.termAt(m.index) == m.logTerm) {
      node: { ...n, log: n.log.appendTo(m.index, m.entries), commit: higher(n.commit, lower(m.commit, last)) },
      answers: Set({ ...answer, index: last }),
    }
    // In the source, a refusal has no index.
    else { node: n, answers: Set({ ...answer, index: m.index, reject: true }) }
  }

  // An entry is committed if a majority has it and it is of the term of the leader. All before it are committed with it.
  pure def handleAppResp(n: Node, m: Message): Node =
    if (n.role != Leader or m.reject) n
    else {
      val acked = n.acked.setBy(m.from, old => higher(old, m.index))
      val agreed = n.log.indices().map(i => i + 1).filter(i => majority(SERVERS.filter(s => acked.get(s) >= i)))
      val most = agreed.fold(0, higher)
      { ...n, acked: acked, commit: if (n.log.termAt(most) == n.term) higher(n.commit, most) else n.commit }
    }

  pure def handle(before: Node, me: int, m: Message): Result = {
    // A higher term makes everybody a follower, before anything else.
    val n = if (m.term > before.term) before.follow(m.term, if (m.kind == App) m.from else NONE) else before
    // In the source, a request of an older term gets a refusal.
    if (m.term < before.term) { node: before, answers: Set() }
    else match m.kind {
      | Vote => handleVote(n, me, m)
      | VoteResp => { node: handleVoteResp(n, me, m), answers: Set() }
      | App => handleApp(n, me, m)
      | AppResp => { node: handleAppResp(n, m), answers: Set() }
    }
  }

  // The time is up for a server that hears of no leader.
  action campaign(i: int): bool = {
    val n = nodes.get(i)
    val sent = SERVERS.exclude(Set(i)).map(j => { ...EMPTY, kind: Vote, from: i, to: j, term: n.term + 1, index: n.log.length(), logTerm: n.log.lastTerm() })
    all {
      i.in(CANDIDATES), n.role != Leader, n.term < TERMS, n.log.length() < LOG,
      messages.union(sent).size() <= MESSAGES,
      nodes' = nodes.set(i, { ...n.reset(n.term + 1), role: Candidate, vote: i, yes: Set(i) }),
      messages' = messages.union(sent),
    }
  }

  action propose(i: int): bool = {
    val n = nodes.get(i)
    all {
      n.role == Leader, n.log.length() < LOG,
      nodes' = nodes.set(i, { ...n, log: n.log.append(n.term), acked: n.acked.set(i, n.log.length() + 1) }),
      messages' = messages,
    }
  }

  // A leader sends some entries after one that the other server can have. The library does not send all if they are too large, and none if too many messages are on their way.
  // In the source, the commit index in a message goes only as far as its entries.
  action send(i: int, j: int, index: int, count: int): bool = {
    val n = nodes.get(i)
    val m = { ...EMPTY, kind: App, from: i, to: j, term: n.term, index: index, logTerm: n.log.termAt(index), entries: n.log.slice(index, index + count), commit: n.commit }
    all {
      i != j, n.role == Leader, index >= n.acked.get(j), index + count <= n.log.length(),
      not(m.in(messages)), messages.size() < MESSAGES,
      nodes' = nodes,
      messages' = messages.union(Set(m)),
    }
  }

  action deliver(m: Message): bool = {
    val r = handle(nodes.get(m.to), m.to, m)
    all {
      nodes' = nodes.set(m.to, r.node),
      messages' = messages.exclude(Set(m)).union(r.answers),
    }
  }

  action drop(m: Message): bool = all { nodes' = nodes, messages' = messages.exclude(Set(m)) }

  // The disk has the term, the vote, the log and what is committed.
  action restart(i: int): bool = {
    val n = nodes.get(i)
    all {
      n.role != Follower or n.lead != NONE,
      nodes' = nodes.set(i, n.follow(n.term, NONE)),
      messages' = messages,
    }
  }

  action init: bool = all {
    nodes' = SERVERS.mapBy(_ => { term: 0, vote: NONE, role: Follower, lead: NONE, log: [], commit: 0, yes: Set(), no: Set(), acked: NOTHING_KNOWN }),
    messages' = Set(),
  }

  action step: bool = any {
    { nondet i = SERVERS.oneOf() any { campaign(i), propose(i), restart(i) } },
    { nondet i = SERVERS.oneOf() nondet j = SERVERS.oneOf() nondet index = 0.to(LOG).oneOf() nondet count = 0.to(LOG).oneOf() send(i, j, index, count) },
    { nondet m = messages.oneOf() any { deliver(m), drop(m) } },
  }

  // The properties of the paper about Raft.
  invariant oneLeader = SERVERS.forall(i => SERVERS.forall(j =>
    i != j and nodes.get(i).role == Leader and nodes.get(j).role == Leader implies nodes.get(i).term != nodes.get(j).term))
  invariant sameCommitted = SERVERS.forall(i => SERVERS.forall(j => {
    val both = lower(nodes.get(i).commit, nodes.get(j).commit)
    nodes.get(i).log.slice(0, both) == nodes.get(j).log.slice(0, both)
  }))
  invariant leaderHasCommitted = SERVERS.forall(l => SERVERS.forall(i => and {
    nodes.get(l).role == Leader, nodes.get(l).term >= nodes.get(i).term,
  } implies nodes.get(i).commit <= nodes.get(l).log.length()))
}

// s: the servers. c: those that can start an election, if it is not two. t: the terms. l: the length of the log. m: the messages on their way.
// s3t2l1m2 is only for a quick test: the first entry of a leader fills the log, so nobody can propose anything.
module s3t2l1m2 { import raft(SERVERS = Set(1, 2, 3), CANDIDATES = Set(1, 2), TERMS = 2, LOG = 1, MESSAGES = 2).* action historyInit = init action historyStep = step }
module s3t2l2m2 { import raft(SERVERS = Set(1, 2, 3), CANDIDATES = Set(1, 2), TERMS = 2, LOG = 2, MESSAGES = 2).* action historyInit = init action historyStep = step }

// This one is too large to visit all states.
module s5c2t3l3m8 { import raft(SERVERS = Set(1, 2, 3, 4, 5), CANDIDATES = Set(1, 2), TERMS = 3, LOG = 3, MESSAGES = 8).* action historyInit = init action historyStep = step }
