// Package model is the Raft library of etcd, with one action for each call of the library, as ../raft.qnt. It is a port for an experiment with models in Go, see docs/gointml.md.
//
// Derived from tla/etcdraft.tla of https://github.com/etcd-io/raft (Copyright 2024 The etcd Authors, Apache License 2.0). It is changed:
//   - It is written in Go, without changes of the members, snapshots and heartbeats, and with bigger steps, since one call of the library does several steps of that model.
//   - The network can lose messages and change their order, but does not repeat them. Two equal messages are one.
//   - "In the source" marks the places where that model does something else than the library.
package model

import "github.com/ymmt2005/goint/spec"

// Setting has the limits that keep the model finite.
type Setting struct {
	// The servers have the numbers from 1. The first ones are Candidates: only these start an election.
	Servers, Candidates int
	// Terms is the highest term, Log the longest log, and Messages how many messages can be on their way.
	Terms, Log, Messages int
}

var Settings = map[string]Setting{
	// This is only for a quick test: the first entry of a leader fills the log, so nobody can propose anything.
	"quick": {Servers: 3, Candidates: 2, Terms: 2, Log: 1, Messages: 2},
	"pair":  {Servers: 2, Candidates: 2, Terms: 2, Log: 2, Messages: 2},
	"small": {Servers: 3, Candidates: 2, Terms: 2, Log: 2, Messages: 2},
	// This one is too large to visit all states.
	"large": {Servers: 5, Candidates: 2, Terms: 3, Log: 3, Messages: 8},
}

type Role string

const (
	Follower  Role = "Follower"
	Candidate Role = "Candidate"
	Leader    Role = "Leader"
)

// None is no server.
const None = 0

// Node is a server.
type Node struct {
	Term, Vote int
	Role       Role
	Lead       int
	// Log is what this server has written down. Of each entry, the model has only the term of the leader that added it.
	Log    spec.List[int]
	Commit int
	// Yes and No are the answers to a candidate.
	Yes, No spec.Set[int]
	// Match is for a leader: how many entries of its log each server has confirmed.
	Match spec.Map[int, int]
}

type Kind string

const (
	Vote     Kind = "Vote"
	VoteResp Kind = "VoteResp"
	App      Kind = "App"
	AppResp  Kind = "AppResp"
)

// Message has the names of the library for its fields. Index and LogTerm are the last entry of a candidate, or the one before the Entries of a leader.
type Message struct {
	Kind           Kind
	From, To       int
	Term           int
	Index, LogTerm int
	Entries        spec.List[int]
	Commit         int
	Reject         bool
}

// Raft is the state.
type Raft struct {
	Setting Setting
	Nodes   spec.Map[int, Node]
	// Messages can overtake each other.
	Messages spec.Set[Message]
}

func (s *Raft) Init(setting Setting) {
	s.Setting = setting
	for i := range setting.Servers {
		s.Nodes.Set(i+1, Node{Role: Follower})
	}
}

func (s *Raft) Step() {
	spec.Any(
		func() {
			i := spec.OneOf(s.servers())
			n := s.Nodes.At(i)
			spec.Any(
				func() {
					// The time is up for a server that hears of no leader.
					spec.Require(i <= s.Setting.Candidates && n.Role != Leader && n.Term < s.Setting.Terms && n.Log.Len() < s.Setting.Log)
					spec.Require(s.Messages.Union(s.voteRequests(i)).Len() <= s.Setting.Messages)
					s.Campaign(i)
				},
				func() {
					spec.Require(n.Role == Leader && n.Log.Len() < s.Setting.Log)
					s.Propose(i)
				},
				func() {
					spec.Require(n.Role != Follower || n.Lead != None)
					s.Restart(i)
				},
			)
		},
		func() {
			// A leader sends some entries after one that the other server can have. The library does not send all if they are too large, and none if
			// too many messages are on their way.
			i := spec.OneOf(s.servers())
			j := spec.OneOf(s.others(i))
			n := s.Nodes.At(i)
			spec.Require(n.Role == Leader)
			index := spec.OneOf(spec.Below(n.Log.Len() + 1))
			count := spec.OneOf(spec.Below(n.Log.Len() - index + 1))
			spec.Require(index >= n.Match.At(j))
			spec.Require(!s.Messages.Has(s.entries(i, j, index, count)) && s.Messages.Len() < s.Setting.Messages)
			s.Send(i, j, index, count)
		},
		func() {
			m := spec.OneOf(s.Messages)
			spec.Any(func() { s.Deliver(m) }, func() { s.Drop(m) })
		},
	)
}

// Campaign starts an election.
func (s *Raft) Campaign(i int) {
	s.Messages = s.Messages.Union(s.voteRequests(i))
	n := s.Nodes.At(i).reset(s.Nodes.At(i).Term + 1)
	n.Role = Candidate
	n.Vote = i
	n.Yes = spec.SetOf(i)
	s.Nodes.Set(i, n)
}

// Propose gives a leader a new entry.
func (s *Raft) Propose(i int) {
	n := s.Nodes.At(i)
	n.Log.Append(n.Term)
	n.Match.Set(i, n.Log.Len())
	s.Nodes.Set(i, n)
}

// Send is a leader that sends entries to another server.
func (s *Raft) Send(i, j, index, count int) {
	s.Messages.Add(s.entries(i, j, index, count))
}

// Drop is the network, which loses a message.
func (s *Raft) Drop(m Message) { s.Messages.Remove(m) }

// Restart is a server that starts again. The disk has the term, the vote, the log and what is committed.
func (s *Raft) Restart(i int) {
	s.Nodes.Set(i, s.Nodes.At(i).follow(s.Nodes.At(i).Term, None))
}

// Deliver gives a message to its server.
func (s *Raft) Deliver(m Message) {
	s.Messages.Remove(m)
	n := s.Nodes.At(m.To)
	if m.Term < n.Term {
		return // In the source, a request of an older term gets a refusal.
	}
	if m.Term > n.Term {
		// A higher term makes everybody a follower, before anything else.
		lead := None
		if m.Kind == App {
			lead = m.From
		}
		n = n.follow(m.Term, lead)
	}
	switch m.Kind {
	case Vote:
		s.handleVote(n, m)
	case VoteResp:
		s.handleVoteResp(n, m)
	case App:
		s.handleApp(n, m)
	case AppResp:
		s.handleAppResp(n, m)
	}
}

// handleVote is a server that gets the request of a candidate.
// In the source, a server that knows the leader of the term can still give its vote to somebody else, if it has not voted.
func (s *Raft) handleVote(n Node, m Message) {
	free := n.Vote == m.From || n.Vote == None && n.Lead == None
	upToDate := m.LogTerm > n.lastTerm() || m.LogTerm == n.lastTerm() && m.Index >= n.Log.Len()
	grant := free && upToDate
	if grant {
		n.Vote = m.From
	}
	s.Nodes.Set(m.To, n)
	s.Messages.Add(Message{Kind: VoteResp, From: m.To, To: m.From, Term: n.Term, Reject: !grant})
}

func (s *Raft) handleVoteResp(n Node, m Message) {
	switch {
	case n.Role != Candidate || n.Yes.Has(m.From) || n.No.Has(m.From):
		// Only the first answer of a server counts.
	case m.Reject:
		n.No.Add(m.From)
		if !s.majority(s.servers().Minus(n.No)) {
			// The others are not enough any more. In the source, a candidate can give up at any time, and never has to.
			n = n.follow(n.Term, None)
		}
	default:
		n.Yes.Add(m.From)
		if s.majority(n.Yes) {
			n = n.win(m.To)
		}
	}
	s.Nodes.Set(m.To, n)
}

// handleApp is a server that gets entries of a leader.
func (s *Raft) handleApp(n Node, m Message) {
	if n.Role == Candidate {
		n = n.follow(m.Term, m.From)
	}
	n.Lead = m.From
	answer := Message{Kind: AppResp, From: m.To, To: m.From, Term: n.Term}
	switch {
	case m.Index < n.Commit:
		answer.Index = n.Commit
	case m.Index <= n.Log.Len() && n.termAt(m.Index) == m.LogTerm:
		answer.Index = m.Index + m.Entries.Len()
		n.Log = appendTo(n.Log, m.Index, m.Entries)
		n.Commit = max(n.Commit, min(m.Commit, answer.Index))
	default:
		// In the source, a refusal has no index.
		answer.Index = m.Index
		answer.Reject = true
	}
	s.Nodes.Set(m.To, n)
	s.Messages.Add(answer)
}

// handleAppResp is a leader that hears which entries a server has.
// An entry is committed if a majority has it and it is of the term of the leader. All before it are committed with it.
func (s *Raft) handleAppResp(n Node, m Message) {
	if n.Role == Leader && !m.Reject {
		if m.Index > n.Match.At(m.From) {
			n.Match.Set(m.From, m.Index)
		}
		for i, term := range n.Log.All() {
			have := spec.Filter(s.servers(), func(j int) bool { return n.Match.At(j) > i })
			if i >= n.Commit && term == n.Term && s.majority(have) {
				n.Commit = i + 1
			}
		}
	}
	s.Nodes.Set(m.To, n)
}

// These are parts of the actions.

func (s *Raft) servers() spec.Set[int] {
	return spec.Below(s.Setting.Servers + 1).Minus(spec.SetOf(None))
}

func (s *Raft) others(i int) spec.Set[int] { return s.servers().Minus(spec.SetOf(i)) }

func (s *Raft) majority(servers spec.Set[int]) bool { return 2*servers.Len() > s.Setting.Servers }

// voteRequests are the messages of a server that starts an election.
func (s *Raft) voteRequests(i int) spec.Set[Message] {
	n := s.Nodes.At(i)
	return spec.Apply(s.others(i), func(j int) Message {
		return Message{Kind: Vote, From: i, To: j, Term: n.Term + 1, Index: n.Log.Len(), LogTerm: n.lastTerm()}
	})
}

// entries is the message of a leader with some entries of its log.
// In the source, the commit index in a message goes only as far as its entries.
func (s *Raft) entries(i, j, index, count int) Message {
	n := s.Nodes.At(i)
	return Message{Kind: App, From: i, To: j, Term: n.Term, Index: index, LogTerm: n.termAt(index), Entries: n.Log.Slice(index, index+count), Commit: n.Commit}
}

func (n Node) termAt(i int) int {
	if i == 0 || i > n.Log.Len() {
		return 0
	}
	return n.Log.At(i - 1)
}

func (n Node) lastTerm() int { return n.termAt(n.Log.Len()) }

// reset forgets what belongs to a role. The vote is for one term.
func (n Node) reset(term int) Node {
	next := Node{Term: term, Role: n.Role, Log: n.Log, Commit: n.Commit}
	if n.Term == term {
		next.Vote = n.Vote
	}
	return next
}

func (n Node) follow(term, lead int) Node {
	n = n.reset(term)
	n.Role = Follower
	n.Lead = lead
	return n
}

// win makes a leader. It appends an entry of its own term, since it can only commit those of older terms together with one of its own.
func (n Node) win(me int) Node {
	n = n.reset(n.Term)
	n.Role = Leader
	n.Lead = me
	n.Log.Append(n.Term)
	n.Match.Set(me, n.Log.Len())
	return n
}

// appendTo puts entries after a place of a log. Those that are there already stay, with what is after them.
func appendTo(log spec.List[int], index int, entries spec.List[int]) spec.List[int] {
	for i, term := range entries.All() {
		if index+i >= log.Len() || log.At(index+i) != term {
			return log.Slice(0, index).Concat(entries)
		}
	}
	return log
}

// These are the properties of the paper about Raft.

// OneLeader: no term has two leaders.
func (s *Raft) OneLeader() bool {
	return spec.ForAll(s.servers(), func(i int) bool {
		return spec.ForAll(s.others(i), func(j int) bool {
			a, b := s.Nodes.At(i), s.Nodes.At(j)
			return a.Role != Leader || b.Role != Leader || a.Term != b.Term
		})
	})
}

// SameCommitted: all servers have the same committed entries, as far as they know them.
func (s *Raft) SameCommitted() bool {
	return spec.ForAll(s.servers(), func(i int) bool {
		return spec.ForAll(s.servers(), func(j int) bool {
			a, b := s.Nodes.At(i), s.Nodes.At(j)
			both := min(a.Commit, b.Commit)
			return a.Log.Slice(0, both) == b.Log.Slice(0, both)
		})
	})
}

// LeaderHasCommitted: a leader has all entries that a server with the same or an older term has committed.
func (s *Raft) LeaderHasCommitted() bool {
	return spec.ForAll(s.servers(), func(i int) bool {
		return spec.ForAll(s.servers(), func(j int) bool {
			a, b := s.Nodes.At(i), s.Nodes.At(j)
			return a.Role != Leader || a.Term < b.Term || b.Commit <= a.Log.Len()
		})
	})
}
