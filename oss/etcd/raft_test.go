package etcd

import (
	"cmp"
	"fmt"
	"io"
	"log"
	"os"
	"reflect"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/mbt"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

// node and message are what the spec says about a server and a message.
type node struct {
	Term   uint64      `json:"term"`
	Vote   uint64      `json:"vote"`
	Role   mbt.Variant `json:"role"`
	Lead   uint64      `json:"lead"`
	Log    []uint64    `json:"log"`
	Commit uint64      `json:"commit"`
	// The library does not show Yes and No, but the end of an election does.
	Yes   []uint64          `json:"yes"`
	No    []uint64          `json:"no"`
	Acked map[uint64]uint64 `json:"acked"`
}

type message struct {
	Kind    mbt.Variant `json:"kind"`
	From    uint64      `json:"from"`
	To      uint64      `json:"to"`
	Term    uint64      `json:"term"`
	Index   uint64      `json:"index"`
	LogTerm uint64      `json:"logTerm"`
	Entries []uint64    `json:"entries"`
	Commit  uint64      `json:"commit"`
	Reject  bool        `json:"reject"`
}

type state struct {
	Nodes    map[uint64]node `json:"nodes"`
	Messages []message       `json:"messages"`
}

// disk also knows the members. They are not in the log, as if a snapshot had them.
type disk struct {
	*raft.MemoryStorage
	members []uint64
}

func (d disk) InitialState() (*pb.HardState, *pb.ConfState, error) {
	hard, _, err := d.MemoryStorage.InitialState()
	return hard, &pb.ConfState{Voters: d.members}, err
}

// server is a server with the real library, and its disk.
type server struct {
	raw  *raft.RawNode
	disk disk
	// applied is how many entries the library has given to the application.
	applied uint64
}

type cluster struct {
	servers  map[uint64]*server
	messages []message
}

var quiet = &raft.DefaultLogger{Logger: log.New(io.Discard, "", 0)}

func (s *server) start(id uint64) error {
	hard, _, err := s.disk.InitialState()
	if err != nil {
		return err
	}
	s.applied = hard.GetCommit()
	s.raw, err = raft.NewRawNode(&raft.Config{
		ID: id, ElectionTick: 10, HeartbeatTick: 1, Storage: s.disk, Applied: s.applied,
		MaxSizePerMsg: 1 << 20, MaxInflightMsgs: 256, Logger: quiet,
	})
	return err
}

func newCluster(ids []uint64) (*cluster, error) {
	c := &cluster{servers: map[uint64]*server{}}
	for _, id := range ids {
		s := &server{disk: disk{raft.NewMemoryStorage(), ids}}
		if err := s.start(id); err != nil {
			return nil, err
		}
		c.servers[id] = s
	}
	return c, nil
}

var kinds = map[pb.MessageType]mbt.Variant{pb.MsgVote: "Vote", pb.MsgVoteResp: "VoteResp", pb.MsgApp: "App", pb.MsgAppResp: "AppResp"}

// flush does what an application does with a Ready: it writes to the disk, applies what is committed, and sends the messages.
func (c *cluster) flush(id uint64) error {
	s := c.servers[id]
	for s.raw.HasReady() {
		rd := s.raw.Ready()
		if !raft.IsEmptyHardState(rd.HardState) {
			if err := s.disk.SetHardState(rd.HardState); err != nil {
				return err
			}
		}
		if err := s.disk.Append(rd.Entries); err != nil {
			return err
		}
		for _, e := range rd.CommittedEntries {
			if term, err := s.disk.Term(e.GetIndex()); err != nil || e.GetIndex() != s.applied+1 || e.GetTerm() != term {
				return fmt.Errorf("server %d gives entry %v to the application after %d others, and its term is %d (%v)", id, e, s.applied, term, err)
			}
			s.applied++
		}
		for _, m := range rd.Messages {
			switch m.GetType() {
			case pb.MsgApp:
				// The spec says when a leader sends entries, and which. So this only has to be one of those that the spec allows.
				if err := s.allows(m); err != nil {
					return err
				}
			case pb.MsgVote, pb.MsgVoteResp, pb.MsgAppResp:
				c.post(message{kinds[m.GetType()], m.GetFrom(), m.GetTo(), m.GetTerm(), m.GetIndex(), logTerm(m), nil, 0, m.GetReject()})
			default:
				return fmt.Errorf("server %d sends %v", id, m)
			}
		}
		s.raw.Advance(rd)
	}
	if commit := s.raw.BasicStatus().HardState.GetCommit(); s.applied != commit {
		return fmt.Errorf("server %d has given %d entries to the application, and %d are committed", id, s.applied, commit)
	}
	return nil
}

// app is the message with which a leader sends the entries after index, as in the spec.
func (s *server) app(from, to, index, count uint64) (message, error) {
	es, err := s.entries(index + 1)
	if err != nil {
		return message{}, err
	}
	if count > uint64(len(es)) {
		return message{}, fmt.Errorf("server %d has %d entries after place %d, want %d", from, len(es), index, count)
	}
	before, err := s.disk.Term(index)
	if err != nil {
		return message{}, err
	}
	hard := s.raw.BasicStatus().HardState
	m := message{Kind: "App", From: from, To: to, Term: hard.GetTerm(), Index: index, LogTerm: before, Commit: hard.GetCommit()}
	for _, e := range es[:count] {
		m.Entries = append(m.Entries, e.GetTerm())
	}
	return m, nil
}

// allows says whether the spec has a step that sends this message of the library.
func (s *server) allows(m *pb.Message) error {
	if match := s.raw.Status().Progress[m.GetTo()].Match; m.GetIndex() < match {
		return fmt.Errorf("server %d, which has %d entries, gets those after place %d", m.GetTo(), match, m.GetIndex())
	}
	want, err := s.app(m.GetFrom(), m.GetTo(), m.GetIndex(), uint64(len(m.Entries)))
	if err != nil {
		return err
	}
	got := message{"App", m.GetFrom(), m.GetTo(), m.GetTerm(), m.GetIndex(), m.GetLogTerm(), nil, m.GetCommit(), m.GetReject()}
	for i, e := range m.Entries {
		if e.GetIndex() != m.GetIndex()+1+uint64(i) {
			return fmt.Errorf("the entries in %v have the wrong places", m)
		}
		got.Entries = append(got.Entries, e.GetTerm())
	}
	if order(got, want) != 0 {
		return fmt.Errorf("the library sends %v, and the spec %v", got, want)
	}
	return nil
}

// logTerm leaves the hint out that comes with a refusal. It only makes the search of the leader for the right place shorter.
func logTerm(m *pb.Message) uint64 {
	if m.GetType() == pb.MsgAppResp {
		return 0
	}
	return m.GetLogTerm()
}

func (c *cluster) post(m message) {
	// A set, as in the spec.
	if !slices.ContainsFunc(c.messages, func(x message) bool { return order(x, m) == 0 }) {
		c.messages = append(c.messages, m)
	}
}

func order(a, b message) int { return cmp.Compare(fmt.Sprint(a), fmt.Sprint(b)) }

func (c *cluster) take(m message) error {
	i := slices.IndexFunc(c.messages, func(x message) bool { return order(x, m) == 0 })
	if i < 0 {
		return fmt.Errorf("nobody has sent %v", m)
	}
	c.messages = slices.Delete(c.messages, i, i+1)
	return nil
}

func (s *server) entries(from uint64) ([]*pb.Entry, error) {
	last, err := s.disk.LastIndex()
	if err != nil || from > last {
		return nil, err
	}
	return s.disk.Entries(from, last+1, 1<<20)
}

func (c *cluster) step(s mbt.Step) error {
	switch s.Action {
	case "campaign", "propose", "restart":
		var d struct {
			I uint64 `json:"i"`
		}
		if err := s.With(&d); err != nil {
			return err
		}
		server := c.servers[d.I]
		if s.Action == "restart" {
			return server.start(d.I)
		}
		act := server.raw.Campaign
		if s.Action == "propose" {
			act = func() error { return server.raw.Propose([]byte("x")) }
		}
		if err := act(); err != nil {
			return err
		}
		return c.flush(d.I)
	case "send":
		var d struct {
			I     uint64 `json:"i"`
			J     uint64 `json:"j"`
			Index uint64 `json:"index"`
			Count uint64 `json:"count"`
		}
		if err := s.With(&d); err != nil {
			return err
		}
		m, err := c.servers[d.I].app(d.I, d.J, d.Index, d.Count)
		if err != nil {
			return err
		}
		c.post(m)
		return nil
	case "deliver", "drop":
		var d struct {
			M message `json:"m"`
		}
		if err := s.With(&d); err != nil {
			return err
		}
		m := d.M
		if err := c.take(m); err != nil || s.Action == "drop" {
			return err
		}
		wire := &pb.Message{From: new(m.From), To: new(m.To), Term: new(m.Term), Index: new(m.Index), LogTerm: new(m.LogTerm), Commit: new(m.Commit), Reject: new(m.Reject)}
		for k, v := range kinds {
			if v == m.Kind {
				wire.Type = k.Enum()
			}
		}
		for i, term := range m.Entries {
			wire.Entries = append(wire.Entries, &pb.Entry{Term: new(term), Index: new(m.Index + 1 + uint64(i))})
		}
		if err := c.servers[m.To].raw.Step(wire); err != nil {
			return err
		}
		return c.flush(m.To)
	}
	return fmt.Errorf("unknown step %v", s)
}

func (c *cluster) view(want state) (state, error) {
	got := state{Nodes: map[uint64]node{}}
	for id, s := range c.servers {
		st := s.raw.Status()
		n := node{
			Term: st.HardState.GetTerm(), Vote: st.HardState.GetVote(), Lead: st.Lead, Commit: st.HardState.GetCommit(), Log: []uint64{},
			Role: map[raft.StateType]mbt.Variant{raft.StateFollower: "Follower", raft.StateCandidate: "Candidate", raft.StateLeader: "Leader"}[st.RaftState],
			Yes:  want.Nodes[id].Yes, No: want.Nodes[id].No, Acked: map[uint64]uint64{},
		}
		es, err := s.entries(1)
		if err != nil {
			return got, err
		}
		for _, e := range es {
			n.Log = append(n.Log, e.GetTerm())
		}
		for other := range c.servers {
			n.Acked[other] = st.Progress[other].Match
		}
		got.Nodes[id] = n
	}
	got.Messages = slices.SortedFunc(slices.Values(c.messages), order)
	slices.SortFunc(want.Messages, order)
	return got, nil
}

func TestRaft(t *testing.T) {
	var source mbt.Source = mbt.Spec{File: "raft.qnt", Module: "s3t2l1m2"}
	if f := os.Getenv("HISTORIES"); f != "" {
		source = mbt.File(f)
	}
	for i, h := range mbt.Histories[state](t, source) {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			var ids []uint64
			for id := range h.States[0].Nodes {
				ids = append(ids, id)
			}
			slices.Sort(ids)
			c, err := newCluster(ids)
			if err != nil {
				t.Fatal(err)
			}
			h.Replay(t, func(n int) error { return c.step(h.Steps[n]) }, func(want state) error {
				got, err := c.view(want)
				if err != nil {
					return err
				}
				for id := range want.Nodes {
					if !reflect.DeepEqual(got.Nodes[id], want.Nodes[id]) {
						return fmt.Errorf("server %d: %+v, want %+v", id, got.Nodes[id], want.Nodes[id])
					}
				}
				if fmt.Sprint(got.Messages) != fmt.Sprint(want.Messages) {
					return fmt.Errorf("messages %v, want %v", got.Messages, want.Messages)
				}
				return nil
			})
		})
	}
}
