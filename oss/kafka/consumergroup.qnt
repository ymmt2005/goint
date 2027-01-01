// The new protocol for consumer groups in Kafka (KIP-848), with one action for each call that reaches the coordinator of the group.
//
// Derived from groupprotocol/consumergroup/consumer_group_protocol.tla of https://github.com/Vanlightly/kafka-tlaplus (Copyright 2022 Jack Vanlightly, MIT License). It is changed:
// - It is written in Quint, and has bigger steps. A client is only what decides which requests it can send. What it does between two requests is a part of the next one: whether the last response
//   arrived or was lost, and whether it has given up partitions. The two mistakes of the Java client that the source describes are repaired, so a client reports all that it may still use.
// - A process that crashes and comes back has a new member ID. So it is another member here, and the old one is silent until its time is up.
// - The coordinator is the one of kfake (https://github.com/twmb/franz-go, pkg/kfake), a cluster for tests. "kfake:" marks where it differs from the source.
module consumergroup {
  // The members have numbers from 1 on. The order of their IDs is that of the numbers.
  const MEMBERS: Set[int]
  // How many partitions each topic has at the start, and at most. 0 stands for a topic that somebody can create later. The topics have numbers from 1 to 9.
  const START: int -> int
  const MOST: int -> int
  // The topics that somebody can delete. A deleted topic does not come back.
  const DELETABLE: Set[int]
  // The sets of topics that a member can subscribe to.
  const SUBSCRIPTIONS: Set[Set[int]]
  // The highest epoch of the group, which keeps the model finite: only messages that are lost do not lead to a new epoch.
  const EPOCHS: int

  // Partition 0 of topic 2 is 20, and partition 1 is 21. So the numbers have the order of the topics.
  pure def topicOf(p: int): int = p / 10
  pure def partitions(topics: int -> int): Set[int] = topics.keys().map(t => 0.to(9).filter(i => i < topics.get(t)).map(i => 10 * t + i)).flatten()
  pure val ORDER: List[int] = range(10, 100).select(p => p.in(partitions(MOST)))
  pure val DELETED = -1

  // A field that is null, since nothing has changed, or its value.
  type Field = Same | These(Set[int])

  // The states of a member: Stable, UnrevokedPartitions and UnreleasedPartitions in the source. An Unrevoked one must give up partitions first, and an Unreleased one waits for those of others.
  type Phase = Steady | Unrevoked | Unreleased

  // previous is the epoch before the last one, for a member that missed a response. assigned is what the coordinator has told the member to own, and revoking what it has told it to give up.
  type Member = { epoch: int, previous: int, phase: Phase, topics: Set[int], target: Set[int], assigned: Set[int], revoking: Set[int] }

  // The epoch is 0 before the first member joins. Then the group does not exist.
  type Group = { epoch: int, members: int -> Member }

  type Status = NoGroup | Empty | Reconciling | Stable

  type Response = Nothing | Accepted({ epoch: int, assignment: Field }) | Left | UnknownMember | FencedEpoch

  // full is a request with all fields, also the time that the member has for giving up partitions. The coordinator answers it with the assignment.
  type Request = { epoch: int, topics: Field, owns: Field, full: bool }

  // What the process of a member knows. Its epoch is 0 if it is not in the group. owns is all that it may still use, and target is what it should have. response is on its way to it.
  type Client = { epoch: int, topics: Set[int], owns: Set[int], target: Set[int], response: Response }

  // topics has the number of partitions, or DELETED.
  var topics: int -> int
  var group: Group
  var clients: int -> Client
  // For the test only: what the group shows as its state, and what the coordinator answers to the last call.
  var status: Status
  var answer: Response

  pure val OUTSIDE: Client = { epoch: 0, topics: Set(), owns: Set(), target: Set(), response: Nothing }
  pure val NEW: Member = { epoch: 0, previous: 0, phase: Steady, topics: Set(), target: Set(), assigned: Set(), revoking: Set() }

  pure def orElse(f: Field, old: Set[int]): Set[int] = match f { | Same => old | These(s) => s }

  // ----- The coordinator -----

  // kfake: the assignor keeps what it can, as the one of Kafka does, but it chooses other partitions than the source. All members get the same number, or one more. Those with the most keep one more.
  // A member with too many gives up the last partitions of its first topic. Then each free partition goes to the member with the fewest.
  pure def assignTargets(members: int -> Member, topics: int -> int): int -> Member = {
    val ids = members.keys()
    val wanted = partitions(topics).filter(p => ids.exists(m => topicOf(p).in(members.get(m).topics)))
    val old = ids.mapBy(m => members.get(m).target.filter(p => p.in(wanted) and topicOf(p).in(members.get(m).topics)))
    def more(a, b) = old.get(a).size() > old.get(b).size() or (old.get(a).size() == old.get(b).size() and a < b)
    def share(m) = wanted.size() / ids.size() + (if (ids.filter(o => o.more(m)).size() < wanted.size() % ids.size()) 1 else 0)
    def sooner(p, q) = topicOf(p) < topicOf(q) or (topicOf(p) == topicOf(q) and p > q)
    val kept = ids.mapBy(m => old.get(m).filter(p => old.get(m).filter(q => q.sooner(p)).size() >= old.get(m).size() - share(m)))
    val free = ORDER.select(p => p.in(wanted) and not(ids.exists(m => p.in(kept.get(m)))))
    val targets = free.foldl(kept, (now, p) => {
      def fewer(a, b) = now.get(a).size() < now.get(b).size() or (now.get(a).size() == now.get(b).size() and a < b)
      val able = ids.filter(m => topicOf(p).in(members.get(m).topics))
      now.setBy(able.fold(0, (a, b) => if (a == 0 or b.fewer(a)) b else a), s => s.union(Set(p)))
    })
    ids.mapBy(m => { ...members.get(m), target: targets.get(m) })
  }

  // kfake: each change leads to a new target at once, while Kafka can compute it later. So the group has no state Assigning, and the epoch of the target is that of the group.
  pure def rebalance(g: Group, members: int -> Member, topics: int -> int): Group = { epoch: g.epoch + 1, members: members.assignTargets(topics) }

  pure def statusOf(g: Group): Status =
    if (g.epoch == 0) NoGroup
    else if (g.members.keys() == Set()) Empty
    else if (g.members.keys().exists(m => g.members.get(m).phase != Steady or g.members.get(m).epoch != g.epoch)) Reconciling
    else Stable

  // A member that says nothing about its partitions still owns them.
  pure def stillOwns(owns: Field, revoking: Set[int]): bool = revoking.intersect(owns.orElse(revoking)) != Set()

  // The member goes on to the epoch of the group, unless it must give up partitions first.
  pure def advance(g: Group, id: int, m: Member, owns: Field): Member = {
    val keep = m.assigned.intersect(m.target)
    val revoking = m.revoking.union(m.assigned.exclude(keep))
    val others = g.members.keys().exclude(Set(id)).map(o => g.members.get(o).assigned.union(g.members.get(o).revoking)).flatten()
    val missing = m.target.exclude(keep)
    // kfake: previous stays, while the source sets it to the epoch. No client here can tell: one that has missed the last response still owns what it must give up, so its epoch is refused anyway.
    if (owns.stillOwns(revoking)) { ...m, phase: Unrevoked, assigned: keep, revoking: revoking }
    else {
      ...m,
      previous: m.epoch, epoch: g.epoch,
      phase: if (missing.intersect(others) == Set()) Steady else Unreleased,
      assigned: keep.union(missing.exclude(others)), revoking: Set(),
    }
  }

  pure def reconcile(g: Group, id: int, before: Member, owns: Field, changed: bool, topics: int -> int): Member = {
    // kfake: a partition is free as soon as the member does not report it any more. In Kafka and the source, it must give up all of them first.
    val m = { ...before, revoking: before.revoking.intersect(owns.orElse(before.revoking)) }
    if (m.phase == Steady and m.epoch == g.epoch) m
    else if (m.phase != Unrevoked or not(owns.stillOwns(m.revoking))) g.advance(id, m, owns)
    else if (changed) {
      // While it gives up partitions, only those of topics that it does not want any more are added.
      val gone = m.assigned.filter(p => not(topicOf(p).in(m.topics) and topics.get(topicOf(p)) > 0))
      { ...m, assigned: m.assigned.exclude(gone), revoking: m.revoking.union(gone) }
    }
    else m
  }

  type Result = { group: Group, answer: Response }

  // A member that the group knows sends a heartbeat, or joins again.
  pure def accept(g: Group, id: int, wants: Field, owns: Field, full: bool, topics: int -> int): Result = {
    val old = g.members.get(id)
    val changed = wants.orElse(old.topics) != old.topics
    val now = if (changed) g.rebalance(g.members.set(id, { ...old, topics: wants.orElse(old.topics) }), topics) else g
    val m = now.reconcile(id, now.members.get(id), owns, changed, topics)
    {
      group: { ...now, members: now.members.set(id, m) },
      answer: Accepted({ epoch: m.epoch, assignment: if (full or m.assigned != old.assigned) These(m.assigned) else Same }),
    }
  }

  pure def handleJoin(g: Group, id: int, wants: Set[int], topics: int -> int): Result =
    // The member can still be there, if the request to leave was lost, or the response to the last request to join.
    if (id.in(g.members.keys())) g.accept(id, These(wants), These(Set()), true, topics)
    else {
      val now = g.rebalance(g.members.put(id, { ...NEW, topics: wants }), topics)
      val m = now.advance(id, now.members.get(id), These(Set()))
      { group: { ...now, members: now.members.set(id, m) }, answer: Accepted({ epoch: m.epoch, assignment: These(m.assigned) }) }
    }

  pure def handleHeartbeat(g: Group, id: int, r: Request, topics: int -> int): Result =
    if (not(id.in(g.members.keys()))) { group: g, answer: UnknownMember }
    else {
      val m = g.members.get(id)
      // A member that missed a response has the previous epoch. It can go on if it owns nothing that it should not have.
      val missedOne = r.epoch == m.previous and r.owns != Same and r.owns.orElse(Set()).subseteq(m.assigned)
      if (r.epoch == m.epoch or missedOne) g.accept(id, r.topics, r.owns, r.full, topics)
      else { group: g, answer: FencedEpoch }
    }

  pure def remove(g: Group, id: int, topics: int -> int): Group = g.rebalance(g.members.keys().exclude(Set(id)).mapBy(m => g.members.get(m)), topics)

  // ----- The clients -----

  // receive is what a client knows after a response. It starts with new partitions at once, but giving up others takes some time.
  pure def receive(c: Client): Client = match c.response {
    | Nothing => c
    | Accepted(a) => { ...c, epoch: a.epoch, owns: c.owns.union(a.assignment.orElse(Set())), target: a.assignment.orElse(c.target), response: Nothing }
    // It gives up everything, and must join again.
    | _ => OUTSIDE
  }

  // A response without any news makes no difference to the client, so it is not kept.
  pure def await(c: Client, r: Response): Client = {
    val waiting = { ...c, response: r }
    if (waiting.receive() == c) c else waiting
  }

  // What a client can know when it sends the next heartbeat: with the last response or without it, and before or after it has given up what it should.
  type View = { client: Client, lost: bool }
  pure def views(c: Client): Set[View] = {
    val without = if (c.response == Nothing) Set() else Set({ client: { ...c, response: Nothing }, lost: true })
    without.union(Set({ client: c.receive(), lost: false })).filter(v => v.client.epoch > 0)
      .map(v => Set(v, { ...v, client: { ...v.client, owns: v.client.target } })).flatten()
  }

  // ----- The steps -----

  action become(g: Group, a: Response): bool = all {
    g.epoch <= EPOCHS,
    group' = g,
    status' = g.statusOf(),
    answer' = a,
  }

  // A member joins, or joins again with its old ID. It does not matter what the group still knows about it.
  action join(m: int, wants: Set[int]): bool = {
    val r = group.handleJoin(m, wants, topics)
    all {
      become(r.group, r.answer),
      clients' = clients.set(m, { ...OUTSIDE, topics: wants }.await(r.answer)),
      topics' = topics,
    }
  }

  // knows is what the member should own as far as it knows. It is not a part of the request.
  action heartbeat(m: int, request: Request, knows: Set[int]): bool = {
    val r = group.handleHeartbeat(m, request, topics)
    val c = clients.get(m)
    all {
      become(r.group, r.answer),
      clients' = clients.set(m, { epoch: request.epoch, topics: request.topics.orElse(c.topics), owns: request.owns.orElse(c.owns), target: knows, response: Nothing }.await(r.answer)),
      topics' = topics,
    }
  }

  // A member gives up everything and leaves. It does not wait for the response.
  action leave(m: int): bool = all {
    clients.get(m) != OUTSIDE,
    if (m.in(group.members.keys())) become(group.remove(m, topics), Left) else become(group, UnknownMember),
    clients' = clients.set(m, OUTSIDE),
    topics' = topics,
  }

  // The coordinator has not heard of a member for too long. The member does not notice that.
  action sessionTimeout(m: int): bool = all {
    m.in(group.members.keys()),
    become(group.remove(m, topics), Nothing),
    clients' = clients,
    topics' = topics,
  }

  // The member sends heartbeats, but it has not given up its partitions in time.
  action rebalanceTimeout(m: int): bool = all {
    m.in(group.members.keys()) and group.members.get(m).revoking != Set(),
    become(group.remove(m, topics), Nothing),
    clients' = clients,
    topics' = topics,
  }

  // kfake: the group notices a change of the topics at once. In the source, it does so with the next heartbeat.
  action changeTopic(t: int, count: int): bool = {
    val now = topics.set(t, count)
    all {
      become(if (group.members.keys().exists(m => t.in(group.members.get(m).topics))) group.rebalance(group.members, now) else group, Nothing),
      clients' = clients,
      topics' = now,
    }
  }

  // The order of the topics is also that of their IDs, which kfake uses. So they are created in this order.
  action createTopic(t: int, count: int): bool = all { topics.get(t) == 0, topics.keys().forall(o => o < t implies topics.get(o) != 0), changeTopic(t, count) }
  action addPartitions(t: int, count: int): bool = all { topics.get(t) > 0, topics.get(t) < count, changeTopic(t, count) }
  action deleteTopic(t: int): bool = all { t.in(DELETABLE), topics.get(t) > 0, changeTopic(t, DELETED) }

  action init: bool = all {
    topics' = START,
    // kfake: the first member makes epoch 1. In the source, the empty group has it already.
    group' = { epoch: 0, members: Map() },
    clients' = MEMBERS.mapBy(_ => OUTSIDE),
    status' = NoGroup,
    answer' = Nothing,
  }

  action step: bool = any {
    { nondet m = MEMBERS.oneOf() nondet wants = SUBSCRIPTIONS.oneOf() join(m, wants) },
    {
      nondet m = MEMBERS.oneOf()
      nondet v = views(clients.get(m)).oneOf()
      nondet wants = SUBSCRIPTIONS.oneOf()
      // After a request without a response, the next one has all fields. Others have what has changed.
      nondet full = Set(true, v.lost).oneOf()
      val c = v.client
      heartbeat(m, {
        epoch: c.epoch, full: full,
        topics: if (full or wants != c.topics) These(wants) else Same,
        owns: if (full or c.owns != clients.get(m).owns) These(c.owns) else Same,
      }, c.target)
    },
    { nondet m = MEMBERS.oneOf() any { leave(m), sessionTimeout(m), rebalanceTimeout(m) } },
    { nondet t = START.keys().oneOf() nondet count = 1.to(MOST.get(t)).oneOf() any { createTopic(t, count), addPartitions(t, count) } },
    { nondet t = START.keys().oneOf() deleteTopic(t) },
  }

  // ----- The invariants of the source -----

  pure def holds(m: Member): Set[int] = m.assigned.union(m.revoking)
  val inGroup = group.members.keys()

  invariant noDoubleCoordAssignment = tuples(inGroup, inGroup).forall(((a, b)) => a != b implies group.members.get(a).holds().intersect(group.members.get(b).holds()) == Set())

  // No partition has two users, whether the last responses arrive or not. A member that the group has given up does not count, since nobody can stop it.
  pure def uses(c: Client): Set[int] = c.owns.union(c.receive().owns)
  invariant noDoubleClientAssignment = tuples(inGroup, inGroup).forall(((a, b)) => a != b implies clients.get(a).uses().intersect(clients.get(b).uses()) == Set())

  invariant validCoordMemberState = inGroup.forall(id => {
    val m = group.members.get(id)
    and {
      m.epoch >= 1, m.previous <= m.epoch, m.epoch <= group.epoch,
      m.assigned.intersect(m.revoking) == Set(),
      (m.phase == Unrevoked) iff (m.revoking != Set()),
    }
  })

  // Each partition of a topic that somebody wants has exactly one owner in the target.
  invariant validTargetAssignment = and {
    tuples(inGroup, inGroup).forall(((a, b)) => a != b implies group.members.get(a).target.intersect(group.members.get(b).target) == Set()),
    inGroup.forall(id => group.members.get(id).target.forall(p => p.in(partitions(topics)) and topicOf(p).in(group.members.get(id).topics))),
    partitions(topics).forall(p => inGroup.exists(id => topicOf(p).in(group.members.get(id).topics)) implies inGroup.exists(id => p.in(group.members.get(id).target))),
  }

  invariant validGroupState = status == group.statusOf() and (status == Stable implies inGroup.forall(id => {
    val m = group.members.get(id)
    m.revoking == Set() and m.assigned == m.target
  }))

  // A member that knows the newest epoch does not use a partition that another member shall get.
  invariant validMemberEpoch = inGroup.forall(id => Set(clients.get(id), clients.get(id).receive()).forall(c =>
    c.epoch == group.epoch implies inGroup.exclude(Set(id)).forall(o => c.owns.intersect(group.members.get(o).target) == Set())))
}

// m: the members. p: the partitions of a single topic, which can get one more if there is a second number. t: the topics, which can change. e: the epochs.
module m2p34e6 { import consumergroup(MEMBERS = 1.to(2), START = Map(1 -> 3), MOST = Map(1 -> 4), DELETABLE = Set(), SUBSCRIPTIONS = Set(Set(1)), EPOCHS = 6).* action historyInit = init action historyStep = step }
module m3p3e5 { import consumergroup(MEMBERS = 1.to(3), START = Map(1 -> 3), MOST = Map(1 -> 3), DELETABLE = Set(), SUBSCRIPTIONS = Set(Set(1)), EPOCHS = 5).* action historyInit = init action historyStep = step }
module m2t2e4 { import consumergroup(MEMBERS = 1.to(2), START = Map(1 -> 2, 2 -> 0), MOST = Map(1 -> 3, 2 -> 2), DELETABLE = Set(2), SUBSCRIPTIONS = Set(Set(1), Set(1, 2)), EPOCHS = 4).* action historyInit = init action historyStep = step }

// This one is too large to visit all states.
module m3t2e6 { import consumergroup(MEMBERS = 1.to(3), START = Map(1 -> 3, 2 -> 0), MOST = Map(1 -> 4, 2 -> 2), DELETABLE = Set(2), SUBSCRIPTIONS = Set(Set(1), Set(2), Set(1, 2)), EPOCHS = 6).* action historyInit = init action historyStep = step }
