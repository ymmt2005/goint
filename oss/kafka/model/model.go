// Package model is the new protocol for consumer groups in Kafka (KIP-848), as ../consumergroup.qnt. It is a port for an experiment with models in Go, see docs/gointml.md.
//
// The members of a group share the partitions of some topics, and no partition may have two users. The coordinator decides who gets what.
// Each change, such as a new member, gives the group a new epoch, and each member a new target, which is what it should have in the end.
// The members get there in steps. With the answer to a heartbeat, the coordinator tells a member what to give up. A later heartbeat says that it has done so. Only then can another member get these partitions.
// Requests and responses can be lost, so a member and the coordinator can know different things.
//
// There is one action for each call that reaches the coordinator, and for each time that runs out there.
//
// Derived from groupprotocol/consumergroup/consumer_group_protocol.tla of https://github.com/Vanlightly/kafka-tlaplus (Copyright 2022 Jack Vanlightly, MIT License). It is changed:
//   - It is written in Go, and has bigger steps. A client is only what decides which requests it can send. What it does between two requests is a part of the next one: whether the last
//     response arrived or was lost, and whether it has given up partitions. The two mistakes of the Java client that the source describes are repaired, so a client reports all that it may still use.
//   - A process that crashes and comes back has a new member ID. So it is another member here, and the old one is silent until its time is up.
//   - The coordinator is the one of kfake (https://github.com/twmb/franz-go, pkg/kfake), a cluster for tests. "kfake:" marks where it differs from the source.
package model

import "github.com/ymmt2005/goint/spec"

// Setting has the limits that keep the model finite.
type Setting struct {
	// Members have numbers from 1 on. The order of their IDs is that of the numbers.
	Members int
	// Topics have numbers from 1 on, too.
	Topics spec.Map[int, Topic]
	// Subscriptions are the sets of topics that a member can subscribe to.
	Subscriptions spec.Set[spec.Set[int]]
	// Epochs is the highest epoch of the group. Without a limit, members could join and leave for ever.
	Epochs int
}

// Topic says what can happen to a topic.
type Topic struct {
	// Start and Most are how many partitions it has at the start, and at most. With 0 at the start, somebody can create it later.
	Start, Most int
	// Deletable is whether somebody can delete it. A deleted topic does not come back.
	Deletable bool
}

var Settings = map[string]Setting{
	"one topic": {
		Members: 2, Epochs: 6,
		Topics:        spec.MapOf(map[int]Topic{1: {Start: 3, Most: 4}}),
		Subscriptions: spec.SetOf(spec.SetOf(1)),
	},
	"two topics": {
		Members: 2, Epochs: 4,
		Topics:        spec.MapOf(map[int]Topic{1: {Start: 2, Most: 3}, 2: {Most: 2, Deletable: true}}),
		Subscriptions: spec.SetOf(spec.SetOf(1), spec.SetOf(1, 2)),
	},
	"three members": {
		Members: 3, Epochs: 5,
		Topics:        spec.MapOf(map[int]Topic{1: {Start: 3, Most: 3}}),
		Subscriptions: spec.SetOf(spec.SetOf(1)),
	},
	// This one is too large to visit all states.
	"large": {
		Members: 3, Epochs: 6,
		Topics:        spec.MapOf(map[int]Topic{1: {Start: 3, Most: 4}, 2: {Most: 2, Deletable: true}}),
		Subscriptions: spec.SetOf(spec.SetOf(1), spec.SetOf(2), spec.SetOf(1, 2)),
	},
}

// Partition is one of a topic. The first one has the index 0.
type Partition struct{ Topic, Index int }

// Field is a field of a request or a response. It is nil if nothing has changed.
type Field interface{ isField() }

type (
	TopicSet     struct{ Set spec.Set[int] }
	PartitionSet struct{ Set spec.Set[Partition] }
)

func (TopicSet) isField()     {}
func (PartitionSet) isField() {}

func topicsOr(f Field, old spec.Set[int]) spec.Set[int] {
	if now, ok := f.(TopicSet); ok {
		return now.Set
	}
	return old
}

func partitionsOr(f Field, old spec.Set[Partition]) spec.Set[Partition] {
	if now, ok := f.(PartitionSet); ok {
		return now.Set
	}
	return old
}

// Phase is the state of a member. In the source, these are Stable, UnrevokedPartitions and UnreleasedPartitions.
type Phase string

const (
	Steady Phase = "steady"
	// Unrevoked: it must give up partitions first.
	Unrevoked Phase = "unrevoked"
	// Unreleased: it waits for the partitions of others.
	Unreleased Phase = "unreleased"
)

// Member is what the coordinator knows about a member.
type Member struct {
	// Epoch is the epoch of the group that the member has reached. It stays behind while the member must give up partitions. Previous is the one before, for a member that missed a response.
	Epoch, Previous int
	Phase           Phase
	Topics          spec.Set[int]
	Target          spec.Set[Partition]
	// Assigned is what the coordinator has told the member to own, and Revoking what it has told it to give up.
	Assigned, Revoking spec.Set[Partition]
}

func (m Member) wants(p Partition) bool { return m.Topics.Has(p.Topic) }

// holds is all that nobody else can get yet.
func (m Member) holds() spec.Set[Partition] { return m.Assigned.Union(m.Revoking) }

// Group has the epoch 0 before the first member joins. Then the group does not exist.
type Group struct {
	Epoch   int
	Members spec.Map[int, Member]
}

// Status is what the group shows as its state. The strings are those of kfake, and the test compares them.
type Status string

const (
	NoGroup     Status = "NoGroup"
	Empty       Status = "Empty"
	Reconciling Status = "Reconciling"
	Stable      Status = "Stable"
)

// Response is what the coordinator answers. It is nil if there is none.
type Response interface{ isResponse() }

type (
	// Accepted has the partitions that the member may use.
	Accepted struct {
		Epoch      int
		Assignment Field
	}
	// Left is the answer to a member that leaves.
	Left struct{}
	// UnknownMember: the group does not have this member any more, so it must join again.
	UnknownMember struct{}
	// FencedEpoch: the request has a wrong epoch, so the member must join again.
	FencedEpoch struct{}
)

func (Accepted) isResponse()      {}
func (Left) isResponse()          {}
func (UnknownMember) isResponse() {}
func (FencedEpoch) isResponse()   {}

// Request is a heartbeat.
type Request struct {
	Epoch int
	// Topics has those that the member wants, and Owns the partitions that it may still use.
	Topics, Owns Field
	// Full is a request with all fields, also the time that the member has for giving up partitions. The coordinator answers it with the assignment.
	Full bool
}

// Client is what the process of a member knows. Its epoch is 0 if it is not in the group.
type Client struct {
	Epoch  int
	Topics spec.Set[int]
	// Owns is all that it may still use, and Target is what it should have.
	Owns, Target spec.Set[Partition]
	// Response is on its way to the client.
	Response Response
}

// Kafka is the state.
type Kafka struct {
	Setting Setting
	// Counts has the number of partitions of each topic: 0 if nobody has created it yet, or Deleted.
	Counts  spec.Map[int, int]
	Group   Group
	Clients spec.Map[int, Client]
}

const Deleted = -1

// Init has no group. kfake: the first member makes epoch 1. In the source, the empty group has it already.
func (k *Kafka) Init(setting Setting) {
	k.Setting = setting
	for t := range setting.Topics.Keys().All() {
		k.Counts.Set(t, setting.Topics.At(t).Start)
	}
	for i := range setting.Members {
		k.Clients.Set(i+1, Client{})
	}
}

func (k *Kafka) Step() {
	// The epoch is too high only after an action. So Step works out the group before, as the action does it, and leaves out the call.
	inLimit := func(g Group) bool { return g.Epoch <= k.Setting.Epochs }
	spec.Any(
		func() {
			id := spec.OneOf(k.Clients.Keys())
			wants := spec.OneOf(k.Setting.Subscriptions)
			after, _ := k.Group.join(id, wants, k.Counts)
			spec.Require(inLimit(after))
			k.Join(id, wants)
		},
		func() {
			id := spec.OneOf(k.Clients.Keys())
			view := spec.OneOf(k.Clients.At(id).views())
			wants := spec.OneOf(k.Setting.Subscriptions)
			// A request has all fields, or only what has changed. After one without a response, it must have all.
			full := spec.OneOf(spec.SetOf(true, false))
			spec.Require(full || !view.Lost)
			c := view.Client
			r := Request{Epoch: c.Epoch, Full: full}
			if full || wants != c.Topics {
				r.Topics = TopicSet{wants}
			}
			if full || c.Owns != k.Clients.At(id).Owns {
				r.Owns = PartitionSet{c.Owns}
			}
			after, _ := k.Group.heartbeat(id, r, k.Counts)
			spec.Require(inLimit(after))
			k.Heartbeat(id, r, c.Target)
		},
		func() {
			id := spec.OneOf(k.Clients.Keys())
			spec.Require(k.Clients.At(id) != Client{})
			spec.Require(!k.Group.Members.Has(id) || inLimit(k.Group.remove(id, k.Counts)))
			k.Leave(id)
		},
		func() {
			id := spec.OneOf(k.Group.Members.Keys())
			spec.Require(inLimit(k.Group.remove(id, k.Counts)))
			spec.Any(
				func() { k.SessionTimeout(id) },
				func() {
					spec.Require(k.Group.Members.At(id).Revoking.Len() > 0)
					k.RebalanceTimeout(id)
				},
			)
		},
		func() {
			t := spec.OneOf(k.Counts.Keys())
			has := k.Counts.At(t)
			last := spec.OneOf(spec.Below(k.Setting.Topics.At(t).Most))
			count := last + 1
			spec.Require(count > has && inLimit(k.Group.changeTopic(t, k.withTopic(t, count))))
			spec.Any(
				func() {
					// The order of the topics is also that of their IDs, which kfake uses. So they are created in this order.
					spec.Require(has == 0 && spec.ForAll(k.Counts.Keys(), func(o int) bool { return o >= t || k.Counts.At(o) != 0 }))
					k.CreateTopic(t, count)
				},
				func() {
					spec.Require(has > 0)
					k.AddPartitions(t, count)
				},
			)
		},
		func() {
			t := spec.OneOf(k.Counts.Keys())
			spec.Require(k.Setting.Topics.At(t).Deletable && k.Counts.At(t) > 0)
			spec.Require(inLimit(k.Group.changeTopic(t, k.withTopic(t, Deleted))))
			k.DeleteTopic(t)
		},
	)
}

// Join is a member that joins, or joins again with its old ID. It does not matter what the group still knows about it.
func (k *Kafka) Join(id int, wants spec.Set[int]) Response {
	group, answer := k.Group.join(id, wants, k.Counts)
	k.Group = group
	k.Clients.Set(id, Client{Topics: wants}.await(answer))
	return answer
}

// Heartbeat is a request of a member. target is what the member should own as far as it knows. It is not a part of the request.
func (k *Kafka) Heartbeat(id int, r Request, target spec.Set[Partition]) Response {
	group, answer := k.Group.heartbeat(id, r, k.Counts)
	k.Group = group
	c := k.Clients.At(id)
	c = Client{Epoch: r.Epoch, Topics: topicsOr(r.Topics, c.Topics), Owns: partitionsOr(r.Owns, c.Owns), Target: target}
	k.Clients.Set(id, c.await(answer))
	return answer
}

// Leave is a member that gives up everything and leaves. It does not wait for the response.
func (k *Kafka) Leave(id int) Response {
	k.Clients.Set(id, Client{})
	if !k.Group.Members.Has(id) {
		return UnknownMember{}
	}
	k.Group = k.Group.remove(id, k.Counts)
	return Left{}
}

// SessionTimeout is a coordinator that has not heard of a member for too long. The member does not notice that.
func (k *Kafka) SessionTimeout(id int) { k.Group = k.Group.remove(id, k.Counts) }

// RebalanceTimeout is a member that sends heartbeats, but has not given up its partitions in time.
func (k *Kafka) RebalanceTimeout(id int) { k.Group = k.Group.remove(id, k.Counts) }

// CreateTopic and AddPartitions do the same here, but these are different requests.
func (k *Kafka) CreateTopic(t, count int) { k.changeTopic(t, count) }

// AddPartitions gives a topic more partitions.
func (k *Kafka) AddPartitions(t, count int) { k.changeTopic(t, count) }

// DeleteTopic takes a topic and its partitions away.
func (k *Kafka) DeleteTopic(t int) { k.changeTopic(t, Deleted) }

func (k *Kafka) changeTopic(t, count int) {
	k.Counts = k.withTopic(t, count)
	k.Group = k.Group.changeTopic(t, k.Counts)
}

func (k *Kafka) withTopic(t, count int) spec.Map[int, int] {
	counts := k.Counts
	counts.Set(t, count)
	return counts
}

// ----- The coordinator -----

func (g Group) join(id int, wants spec.Set[int], counts spec.Map[int, int]) (Group, Response) {
	nothing := PartitionSet{}
	if g.Members.Has(id) {
		// The member can still be there, if the request to leave was lost, or the response to the last request to join.
		return g.accept(id, TopicSet{wants}, nothing, true, counts)
	}
	g.Members.Set(id, Member{Phase: Steady, Topics: wants})
	g = g.rebalance(counts)
	m := g.advance(id, g.Members.At(id), nothing)
	g.Members.Set(id, m)
	return g, Accepted{m.Epoch, PartitionSet{m.Assigned}}
}

func (g Group) heartbeat(id int, r Request, counts spec.Map[int, int]) (Group, Response) {
	if !g.Members.Has(id) {
		return g, UnknownMember{}
	}
	m := g.Members.At(id)
	// A member that missed a response has the previous epoch. It can go on if it owns nothing that it should not have.
	owns, ok := r.Owns.(PartitionSet)
	missedOne := r.Epoch == m.Previous && ok && owns.Set.SubsetOf(m.Assigned)
	if r.Epoch != m.Epoch && !missedOne {
		return g, FencedEpoch{}
	}
	return g.accept(id, r.Topics, r.Owns, r.Full, counts)
}

// accept is for a member that the group knows, which sends a heartbeat or joins again.
func (g Group) accept(id int, wants, owns Field, full bool, counts spec.Map[int, int]) (Group, Response) {
	old := g.Members.At(id)
	now := topicsOr(wants, old.Topics)
	changed := now != old.Topics
	if changed {
		m := old
		m.Topics = now
		g.Members.Set(id, m)
		g = g.rebalance(counts)
	}
	m := g.reconcile(id, g.Members.At(id), owns, changed, counts)
	g.Members.Set(id, m)
	answer := Accepted{Epoch: m.Epoch}
	if full || m.Assigned != old.Assigned {
		answer.Assignment = PartitionSet{m.Assigned}
	}
	return g, answer
}

// reconcile brings a member closer to its target. changed is whether it wants other topics now.
func (g Group) reconcile(id int, m Member, owns Field, changed bool, counts spec.Map[int, int]) Member {
	// kfake: a partition is free as soon as the member does not report it any more. In Kafka and the source, it must give up all of them first.
	m.Revoking = m.Revoking.Intersect(partitionsOr(owns, m.Revoking))
	if m.Phase == Steady && m.Epoch == g.Epoch {
		return m
	}
	if m.Phase != Unrevoked || m.Revoking.Len() == 0 {
		return g.advance(id, m, owns)
	}
	if changed {
		// While it gives up partitions, only those of topics that it does not want any more, or that are deleted, are added.
		gone := spec.Filter(m.Assigned, func(p Partition) bool { return !m.wants(p) || counts.At(p.Topic) <= 0 })
		m.Assigned = m.Assigned.Minus(gone)
		m.Revoking = m.Revoking.Union(gone)
	}
	return m
}

// advance is a member that goes on to the epoch of the group, unless it must give up partitions first.
func (g Group) advance(id int, m Member, owns Field) Member {
	keep := m.Assigned.Intersect(m.Target)
	m.Revoking = m.Revoking.Union(m.Assigned.Minus(keep))
	m.Assigned = keep
	// A member that says nothing about its partitions still owns them.
	if m.Revoking.Intersect(partitionsOr(owns, m.Revoking)).Len() > 0 {
		// kfake: Previous stays, while the source sets it to the epoch. No client here can tell: one that has missed the last response still owns what it must give up, so its epoch is refused anyway.
		m.Phase = Unrevoked
		return m
	}
	var others spec.Set[Partition]
	for o := range g.Members.Keys().All() {
		if o != id {
			others = others.Union(g.Members.At(o).holds())
		}
	}
	missing := m.Target.Minus(keep)
	m.Phase = Steady
	if missing.Intersect(others).Len() > 0 {
		m.Phase = Unreleased
	}
	m.Previous, m.Epoch = m.Epoch, g.Epoch
	m.Assigned = keep.Union(missing.Minus(others))
	m.Revoking = spec.SetOf[Partition]()
	return m
}

func partitions(counts spec.Map[int, int]) spec.Set[Partition] {
	var all spec.Set[Partition]
	for t := range counts.Keys().All() {
		for i := range counts.At(t) {
			all.Add(Partition{t, i})
		}
	}
	return all
}

// rebalance gives the members new targets.
//
// kfake: each change leads to a new target at once, while Kafka can compute it later. So the group has no state Assigning, and the epoch of the target is that of the group.
//
// kfake: the assignor keeps what it can, as the one of Kafka does, but it chooses other partitions than the source. All members get the same number, or one more. Those with the most keep one more.
// A member with too many gives up the last partitions of its first topic. Then each free partition goes to the member with the fewest.
func (g Group) rebalance(counts spec.Map[int, int]) Group {
	before, ids := g.Members, g.Members.Keys()
	wanted := spec.Filter(partitions(counts), func(p Partition) bool {
		return spec.Exists(ids, func(id int) bool { return before.At(id).wants(p) })
	})
	old := func(id int) spec.Set[Partition] {
		return spec.Filter(before.At(id).Target.Intersect(wanted), before.At(id).wants)
	}
	more := func(a, b int) bool { return old(a).Len() > old(b).Len() || old(a).Len() == old(b).Len() && a < b }
	// sooner is the order in which a member gives up partitions.
	sooner := func(p, q Partition) bool { return p.Topic < q.Topic || p.Topic == q.Topic && p.Index > q.Index }

	free := wanted
	for id := range ids.All() {
		share := wanted.Len() / ids.Len()
		if spec.Filter(ids, func(o int) bool { return more(o, id) }).Len() < wanted.Len()%ids.Len() {
			share++
		}
		m := before.At(id)
		m.Target = spec.Filter(old(id), func(p Partition) bool {
			return spec.Filter(old(id), func(q Partition) bool { return sooner(q, p) }).Len() >= old(id).Len()-share
		})
		free = free.Minus(m.Target)
		g.Members.Set(id, m)
	}
	// The order matters: by topic, and then by index, since these are the fields of a Partition in this order.
	for p := range free.All() {
		fewest := 0
		for id := range ids.All() {
			if before.At(id).wants(p) && (fewest == 0 || g.Members.At(id).Target.Len() < g.Members.At(fewest).Target.Len()) {
				fewest = id
			}
		}
		m := g.Members.At(fewest)
		m.Target.Add(p)
		g.Members.Set(fewest, m)
	}
	g.Epoch++
	return g
}

func (g Group) remove(id int, counts spec.Map[int, int]) Group {
	g.Members.Delete(id)
	return g.rebalance(counts)
}

// changeTopic is for a group when the topic t has changed.
// kfake: the group notices it at once. In the source, it does so with the next heartbeat.
func (g Group) changeTopic(t int, counts spec.Map[int, int]) Group {
	if spec.Exists(g.Members.Keys(), func(id int) bool { return g.Members.At(id).Topics.Has(t) }) {
		return g.rebalance(counts)
	}
	return g
}

// Status is what the group shows.
func (k *Kafka) Status() Status {
	g := k.Group
	behind := func(id int) bool { return g.Members.At(id).Phase != Steady || g.Members.At(id).Epoch != g.Epoch }
	switch {
	case g.Epoch == 0:
		return NoGroup
	case g.Members.Keys().Len() == 0:
		return Empty
	case spec.Exists(g.Members.Keys(), behind):
		return Reconciling
	}
	return Stable
}

// ----- The clients -----

// receive is what a client knows after a response. It starts with new partitions at once, but giving up others takes some time.
func (c Client) receive() Client {
	switch r := c.Response.(type) {
	case nil:
		return c
	case Accepted:
		now := partitionsOr(r.Assignment, spec.SetOf[Partition]())
		return Client{Epoch: r.Epoch, Topics: c.Topics, Owns: c.Owns.Union(now), Target: partitionsOr(r.Assignment, c.Target)}
	default:
		// It gives up everything, and must join again.
		return Client{}
	}
}

// await is a client to which a response is on its way. One without any news makes no difference to the client, so it is not kept.
func (c Client) await(r Response) Client {
	waiting := c
	waiting.Response = r
	if waiting.receive() == c {
		return c
	}
	return waiting
}

// View is what a client can know when it sends the next heartbeat. Lost is whether it has not got the last response.
type View struct {
	Client Client
	Lost   bool
}

// views are those before and after the client has given up what it should.
func (c Client) views() spec.Set[View] {
	all := spec.SetOf(View{Client: c.receive()})
	if c.Response != nil {
		without := c
		without.Response = nil
		all.Add(View{without, true})
	}
	all = spec.Filter(all, func(v View) bool { return v.Client.Epoch > 0 })
	for v := range all.All() {
		v.Client.Owns = v.Client.Target
		all.Add(v)
	}
	return all
}

// ----- The invariants of the source -----

// uses is what a client may use, whether the last response arrives or not.
func (c Client) uses() spec.Set[Partition] { return c.Owns.Union(c.receive().Owns) }

// apart says whether no two members of the group have a partition in common.
func (k *Kafka) apart(of func(id int) spec.Set[Partition]) bool {
	ids := k.Group.Members.Keys()
	return spec.ForAll(ids, func(a int) bool {
		return spec.ForAll(ids, func(b int) bool { return a == b || of(a).Intersect(of(b)).Len() == 0 })
	})
}

// NoDoubleCoordAssignment: the coordinator gives no partition to a member while another one still holds it.
func (k *Kafka) NoDoubleCoordAssignment() bool {
	return k.apart(func(id int) spec.Set[Partition] { return k.Group.Members.At(id).holds() })
}

// NoDoubleClientAssignment: no partition has two users. A member that the group has given up does not count, since nobody can stop it.
func (k *Kafka) NoDoubleClientAssignment() bool {
	return k.apart(func(id int) spec.Set[Partition] { return k.Clients.At(id).uses() })
}

// ValidCoordMemberState: what the coordinator knows about a member fits together.
func (k *Kafka) ValidCoordMemberState() bool {
	return spec.ForAll(k.Group.Members.Keys(), func(id int) bool {
		m := k.Group.Members.At(id)
		return m.Epoch >= 1 && m.Previous <= m.Epoch && m.Epoch <= k.Group.Epoch &&
			m.Assigned.Intersect(m.Revoking).Len() == 0 &&
			(m.Phase == Unrevoked) == (m.Revoking.Len() > 0)
	})
}

// ValidTargetAssignment: each partition of a topic that somebody wants has exactly one owner in the target.
func (k *Kafka) ValidTargetAssignment() bool {
	members, ids := k.Group.Members, k.Group.Members.Keys()
	all := partitions(k.Counts)
	return k.apart(func(id int) spec.Set[Partition] { return members.At(id).Target }) &&
		spec.ForAll(ids, func(id int) bool {
			return spec.ForAll(members.At(id).Target, func(p Partition) bool { return all.Has(p) && members.At(id).wants(p) })
		}) &&
		spec.ForAll(all, func(p Partition) bool {
			return !spec.Exists(ids, func(id int) bool { return members.At(id).wants(p) }) || spec.Exists(ids, func(id int) bool { return members.At(id).Target.Has(p) })
		})
}

// ValidGroupState: in a stable group, each member has its target, and nothing to give up.
func (k *Kafka) ValidGroupState() bool {
	return k.Status() != Stable || spec.ForAll(k.Group.Members.Keys(), func(id int) bool {
		m := k.Group.Members.At(id)
		return m.Revoking.Len() == 0 && m.Assigned == m.Target
	})
}

// ValidMemberEpoch: a member that knows the newest epoch does not use a partition that another member shall get.
func (k *Kafka) ValidMemberEpoch() bool {
	ids := k.Group.Members.Keys()
	return spec.ForAll(ids, func(id int) bool {
		c := k.Clients.At(id)
		return spec.ForAll(spec.SetOf(c, c.receive()), func(c Client) bool {
			return c.Epoch != k.Group.Epoch || spec.ForAll(ids, func(o int) bool { return o == id || c.Owns.Intersect(k.Group.Members.At(o).Target).Len() == 0 })
		})
	})
}
