// Package model_test runs the Raft library of etcd through the model, as ../raft_test.go does with the one in Quint.
package model_test

import (
	"fmt"
	"io"
	"log"
	"testing"

	"github.com/ymmt2005/goint/modeltest"
	"github.com/ymmt2005/goint/oss/etcd/model"
	"github.com/ymmt2005/goint/spec"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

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

// cluster has the servers, and a network that holds the messages until the model says what happens to them.
type cluster struct {
	servers  map[int]*server
	messages spec.Set[model.Message]
}

var quiet = &raft.DefaultLogger{Logger: log.New(io.Discard, "", 0)}

func (s *server) start(id int) error {
	hard, _, err := s.disk.InitialState()
	if err != nil {
		return err
	}
	s.applied = hard.GetCommit()
	s.raw, err = raft.NewRawNode(&raft.Config{
		ID: uint64(id), ElectionTick: 10, HeartbeatTick: 1, Storage: s.disk, Applied: s.applied,
		MaxSizePerMsg: 1 << 20, MaxInflightMsgs: 256, Logger: quiet,
	})
	return err
}

func newCluster(t *testing.T, n int) *cluster {
	c := &cluster{servers: map[int]*server{}}
	var members []uint64
	for i := range n {
		members = append(members, uint64(i+1))
	}
	for i := range n {
		s := &server{disk: disk{raft.NewMemoryStorage(), members}}
		if err := s.start(i + 1); err != nil {
			t.Fatal(err)
		}
		c.servers[i+1] = s
	}
	return c
}

var (
	kinds = map[pb.MessageType]model.Kind{pb.MsgVote: model.Vote, pb.MsgVoteResp: model.VoteResp, pb.MsgApp: model.App, pb.MsgAppResp: model.AppResp}
	types = map[model.Kind]pb.MessageType{model.Vote: pb.MsgVote, model.VoteResp: pb.MsgVoteResp, model.App: pb.MsgApp, model.AppResp: pb.MsgAppResp}
	roles = map[raft.StateType]model.Role{raft.StateFollower: model.Follower, raft.StateCandidate: model.Candidate, raft.StateLeader: model.Leader}
)

// fromLibrary is a message of the library in the model. The entries are only their terms.
func fromLibrary(m *pb.Message) model.Message {
	got := model.Message{
		Kind: kinds[m.GetType()], From: int(m.GetFrom()), To: int(m.GetTo()), Term: int(m.GetTerm()),
		Index: int(m.GetIndex()), LogTerm: int(m.GetLogTerm()), Entries: terms(m.Entries), Commit: int(m.GetCommit()), Reject: m.GetReject(),
	}
	if got.Kind != model.App {
		got.Commit = 0
	}
	if got.Kind == model.AppResp {
		got.LogTerm = 0 // The hint in a refusal. It only makes the search of the leader for the right place shorter.
	}
	return got
}

func toLibrary(m model.Message) *pb.Message {
	index := uint64(m.Index)
	out := &pb.Message{
		Type: types[m.Kind].Enum(), From: new(uint64(m.From)), To: new(uint64(m.To)), Term: new(uint64(m.Term)),
		Index: &index, LogTerm: new(uint64(m.LogTerm)), Commit: new(uint64(m.Commit)), Reject: new(m.Reject),
	}
	for i, term := range m.Entries.All() {
		out.Entries = append(out.Entries, &pb.Entry{Term: new(uint64(term)), Index: new(index + 1 + uint64(i))})
	}
	return out
}

func terms(es []*pb.Entry) (log spec.List[int]) {
	for _, e := range es {
		log.Append(int(e.GetTerm()))
	}
	return log
}

// flush does what an application does with a Ready: it writes to the disk, applies what is committed, and sends the messages.
func (c *cluster) flush(id int) error {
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
				// The model says when a leader sends entries, and which. So this only has to be one of those that the model allows.
				if err := s.allows(m); err != nil {
					return err
				}
			case pb.MsgVote, pb.MsgVoteResp, pb.MsgAppResp:
				c.messages.Add(fromLibrary(m))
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

// app is the message with which a leader sends the entries after index, as in the model.
func (s *server) app(from, to, index, count int) (model.Message, error) {
	es, err := s.entries(uint64(index) + 1)
	if err != nil {
		return model.Message{}, err
	}
	if count > len(es) {
		return model.Message{}, fmt.Errorf("server %d has %d entries after place %d, want %d", from, len(es), index, count)
	}
	before, err := s.disk.Term(uint64(index))
	if err != nil {
		return model.Message{}, err
	}
	hard := s.raw.BasicStatus().HardState
	return model.Message{
		Kind: model.App, From: from, To: to, Term: int(hard.GetTerm()), Index: index, LogTerm: int(before), Entries: terms(es[:count]), Commit: int(hard.GetCommit()),
	}, nil
}

// allows says whether the model has a step that sends this message of the library.
func (s *server) allows(m *pb.Message) error {
	if match := s.raw.Status().Progress[m.GetTo()].Match; m.GetIndex() < match {
		return fmt.Errorf("server %d, which has %d entries, gets those after place %d", m.GetTo(), match, m.GetIndex())
	}
	for i, e := range m.Entries {
		if e.GetIndex() != m.GetIndex()+1+uint64(i) {
			return fmt.Errorf("the entries in %v have the wrong places", m)
		}
	}
	got := fromLibrary(m)
	want, err := s.app(got.From, got.To, got.Index, got.Entries.Len())
	if err != nil {
		return err
	}
	if got != want {
		return fmt.Errorf("the library sends %v, and the model %v", got, want)
	}
	return nil
}

func (s *server) entries(from uint64) ([]*pb.Entry, error) {
	last, err := s.disk.LastIndex()
	if err != nil || from > last {
		return nil, err
	}
	return s.disk.Entries(from, last+1, 1<<20)
}

// These are the actions of the model. The library never refuses one of them, so each error is a mistake.

func (c *cluster) Campaign(i int) error {
	if err := c.servers[i].raw.Campaign(); err != nil {
		return err
	}
	return c.flush(i)
}

func (c *cluster) Propose(i int) error {
	if err := c.servers[i].raw.Propose([]byte("x")); err != nil {
		return err
	}
	return c.flush(i)
}

func (c *cluster) Restart(i int) error { return c.servers[i].start(i) }

func (c *cluster) Send(i, j, index, count int) error {
	m, err := c.servers[i].app(i, j, index, count)
	c.messages.Add(m)
	return err
}

func (c *cluster) Drop(m model.Message) error {
	if !c.messages.Has(m) {
		return fmt.Errorf("nobody has sent %v", m)
	}
	c.messages.Remove(m)
	return nil
}

func (c *cluster) Deliver(m model.Message) error {
	if err := c.Drop(m); err != nil {
		return err
	}
	if err := c.servers[m.To].raw.Step(toLibrary(m)); err != nil {
		return err
	}
	return c.flush(m.To)
}

// Same compares all that the library shows. It does not show Yes and No, but the end of an election does.
func (c *cluster) Same(want *model.Raft) error {
	for id, s := range c.servers {
		es, err := s.entries(1)
		if err != nil {
			return err
		}
		st, n := s.raw.Status(), want.Nodes.At(id)
		got := model.Node{
			Term: int(st.HardState.GetTerm()), Vote: int(st.HardState.GetVote()), Role: roles[st.RaftState], Lead: int(st.Lead),
			Log: terms(es), Commit: int(st.HardState.GetCommit()), Yes: n.Yes, No: n.No,
		}
		for other, p := range st.Progress {
			if p.Match > 0 {
				got.Match.Set(int(other), int(p.Match))
			}
		}
		if got != n {
			return fmt.Errorf("server %d: %+v, want %+v", id, got, n)
		}
	}
	if c.messages != want.Messages {
		return fmt.Errorf("messages %v, want %v", c.messages, want.Messages)
	}
	return nil
}

func TestModel(t *testing.T) { modeltest.Check[model.Setting, *model.Raft](t, ".") }

func TestRaft(t *testing.T) {
	for _, setting := range []string{"pair", "quick"} {
		t.Run(setting, func(t *testing.T) {
			modeltest.Run(t, ".", setting, func(t *testing.T) *cluster { return newCluster(t, model.Settings[setting].Servers) })
		})
	}
}
