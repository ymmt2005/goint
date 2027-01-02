package model

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"

	"github.com/twmb/franz-go/pkg/kerr"
	"github.com/twmb/franz-go/pkg/kfake"
	"github.com/twmb/franz-go/pkg/kmsg"
	"github.com/ymmt2005/goint/modeltest"
	"github.com/ymmt2005/goint/spec"
)

const groupID = "g"

func topicName(t int) string { return "topic-" + strconv.Itoa(t) }
func memberID(m int) string  { return "member-" + strconv.Itoa(m) }
func number(name string) int {
	n, _ := strconv.Atoi(name[strings.LastIndexByte(name, '-')+1:])
	return n
}

// risingIDs makes each topic ID higher than the one before, as the model has it: kfake takes 16 random bytes for it, and its assignor uses their order.
type risingIDs struct{ last atomic.Uint64 }

func (r *risingIDs) Read(p []byte) (int, error) {
	clear(p)
	for b := range slices.Chunk(p, 16) {
		if len(b) == 16 {
			binary.BigEndian.PutUint64(b, r.last.Add(1))
		}
	}
	return len(p), nil
}

func TestMain(m *testing.M) {
	rand.Reader = &risingIDs{}
	os.Exit(m.Run())
}

// A step takes a tick. What runs out does so in the middle of one, so there is never a doubt what comes first.
const tick = time.Second

// cluster is the real coordinator. It has a method for each action of the model.
type cluster struct {
	*kfake.Cluster
	conn   net.Conn
	format *kmsg.RequestFormatter
	sent   int32

	steps []modeltest.Step[*Kafka]
	now   int // the step that the cluster does

	ids    map[[16]byte]int
	lastID [16]byte
	// What the coordinator uses now for the time without a heartbeat, and for each member the time to give up partitions.
	session   time.Duration
	rebalance map[int]time.Duration
}

func newCluster(t *testing.T, steps []modeltest.Step[*Kafka]) *cluster {
	var network kfake.VirtualNetwork
	k, err := kfake.NewCluster(kfake.NumBrokers(1), kfake.ListenFn(network.Listen))
	if err != nil {
		t.Fatal(err)
	}
	c := &cluster{Cluster: k, format: kmsg.NewRequestFormatter(), steps: steps, ids: map[[16]byte]int{}, rebalance: map[int]time.Duration{}}
	c.conn, err = network.DialContext(context.Background(), "tcp", k.ListenAddrs()[0])
	if err != nil {
		k.Close()
		t.Fatal(err)
	}
	t.Cleanup(func() { c.conn.Close(); c.Close() })
	topics := steps[0].State.Counts
	for id := range topics.Keys().All() {
		if n := topics.At(id); n > 0 {
			if err := c.createTopic(id, n); err != nil {
				t.Fatal(err)
			}
		}
	}
	return c
}

// ask sends a request and waits for the response, on one connection for all clients.
func ask[R kmsg.Response](c *cluster, req kmsg.Request) (R, error) {
	var none R
	req.SetVersion(req.MaxVersion())
	c.sent++
	if _, err := c.conn.Write(c.format.AppendRequest(nil, req, c.sent)); err != nil {
		return none, err
	}
	var size [4]byte
	if _, err := io.ReadFull(c.conn, size[:]); err != nil {
		return none, err
	}
	b := make([]byte, binary.BigEndian.Uint32(size[:]))
	if _, err := io.ReadFull(c.conn, b); err != nil {
		return none, err
	}
	if got := int32(binary.BigEndian.Uint32(b)); got != c.sent {
		return none, fmt.Errorf("a response to request %d, want %d", got, c.sent)
	}
	b = b[4:]
	resp := req.ResponseKind()
	if resp.IsFlexible() {
		b = b[1:] // no tags in the header
	}
	if err := resp.ReadFrom(b); err != nil {
		return none, err
	}
	return resp.(R), nil
}

// ----- The future, for the timers -----

// member is the one that a step is about, or 0.
func member(s modeltest.Step[*Kafka]) int {
	switch s.Action {
	case "", "CreateTopic", "AddPartitions", "DeleteTopic":
		return 0
	}
	return s.Args[0].(int)
}

func accepted(s modeltest.Step[*Kafka]) bool {
	return slices.ContainsFunc(s.Answers, func(a any) bool { _, ok := a.(Accepted); return ok })
}

// until is the time from now to a step in the future. If something must run out there, it does so before the step, and else after it.
func (c *cluster) until(step int, runsOut bool) time.Duration {
	d := time.Duration(step-c.now) * tick
	if runsOut {
		return d - tick/2
	}
	return d + tick/2
}

// sessionFrom is how long the coordinator must wait for the member after its request: until its session runs out, or just longer than until its next request.
// So a timer that goes on although it should not shows up in the next steps. A request that is refused does not start the time again. If it does, the time is too long.
func (c *cluster) sessionFrom(id int) time.Duration {
	if !accepted(c.steps[c.now]) {
		return time.Hour
	}
	for i := c.now + 1; i < len(c.steps); i++ {
		if s := c.steps[i]; member(s) == id && (s.Action != "Heartbeat" || accepted(s)) {
			return c.until(i, s.Action == "SessionTimeout")
		}
	}
	return c.until(len(c.steps), false)
}

// startsRevoking says whether a step tells the member to give up more partitions. Then its time for that starts.
func (c *cluster) startsRevoking(step, id int) bool {
	before, now := c.steps[step-1].State.Group.Members.At(id), c.steps[step].State.Group.Members.At(id)
	return member(c.steps[step]) == id && accepted(c.steps[step]) && now.Revoking.Len() > 0 && now.Assigned.Len() < before.Assigned.Len()
}

// rebalanceFrom is like sessionFrom, for the time to give up partitions.
func (c *cluster) rebalanceFrom(id int) time.Duration {
	for i := c.now + 1; i < len(c.steps); i++ {
		if s := c.steps[i]; s.Action == "RebalanceTimeout" && member(s) == id {
			return c.until(i, true)
		}
		if c.steps[i].State.Group.Members.At(id).Revoking.Len() == 0 || c.startsRevoking(i, id) {
			return c.until(i, false)
		}
	}
	return c.until(len(c.steps), false)
}

// ----- The actions -----

// next begins a step.
func (c *cluster) next() {
	time.Sleep(tick)
	c.now++
}

func (c *cluster) Join(id int, wants spec.Set[int]) (Response, error) {
	c.next()
	return c.request(id, Request{Topics: TopicSet{wants}, Owns: PartitionSet{}, Full: true})
}

func (c *cluster) Heartbeat(id int, r Request, _ spec.Set[Partition]) (Response, error) {
	c.next()
	return c.request(id, r)
}

func (c *cluster) Leave(id int) (Response, error) {
	c.next()
	return c.request(id, Request{Epoch: -1})
}

// The time has run out while the step has waited.
func (c *cluster) SessionTimeout(int) error   { c.next(); return nil }
func (c *cluster) RebalanceTimeout(int) error { c.next(); return nil }

func (c *cluster) CreateTopic(t, count int) error { c.next(); return c.createTopic(t, count) }
func (c *cluster) DeleteTopic(t int) error        { c.next(); return c.Cluster.DeleteTopic(topicName(t)) }

func (c *cluster) AddPartitions(t, count int) error {
	c.next()
	req := kmsg.NewPtrCreatePartitionsRequest()
	rt := kmsg.NewCreatePartitionsRequestTopic()
	rt.Topic, rt.Count = topicName(t), int32(count)
	req.Topics = append(req.Topics, rt)
	resp, err := ask[*kmsg.CreatePartitionsResponse](c, req)
	if err != nil {
		return err
	}
	return kerr.ErrorForCode(resp.Topics[0].ErrorCode)
}

func (c *cluster) createTopic(t, count int) error {
	if err := c.Cluster.CreateTopic(topicName(t), int32(count), nil); err != nil {
		return err
	}
	id := c.TopicInfo(topicName(t)).TopicID
	if bytes.Compare(id[:], c.lastID[:]) <= 0 {
		return fmt.Errorf("the ID of topic %d is not the highest", t)
	}
	c.ids[id], c.lastID = t, id
	return nil
}

// request sends what a member sends.
func (c *cluster) request(id int, r Request) (Response, error) {
	req := kmsg.NewPtrConsumerGroupHeartbeatRequest()
	req.Group, req.MemberID, req.MemberEpoch = groupID, memberID(id), int32(r.Epoch)
	if wants, ok := r.Topics.(TopicSet); ok {
		for t := range wants.Set.All() {
			req.SubscribedTopicNames = append(req.SubscribedTopicNames, topicName(t))
		}
	}
	if owns, ok := r.Owns.(PartitionSet); ok {
		req.Topics = []kmsg.ConsumerGroupHeartbeatRequestTopic{}
		for topicID, t := range c.ids {
			rt := kmsg.NewConsumerGroupHeartbeatRequestTopic()
			rt.TopicID = topicID
			for p := range owns.Set.All() {
				if p.Topic == t {
					rt.Partitions = append(rt.Partitions, int32(p.Index))
				}
			}
			if len(rt.Partitions) > 0 {
				req.Topics = append(req.Topics, rt)
			}
		}
	}
	// A client can change its time to give up partitions with each request. The other time is a setting of the group.
	if c.startsRevoking(c.now, id) && c.rebalance[id] != c.rebalanceFrom(id) {
		c.rebalance[id] = c.rebalanceFrom(id)
		req.RebalanceTimeoutMillis = int32(c.rebalance[id].Milliseconds())
	} else if r.Full {
		if c.rebalance[id] == 0 {
			c.rebalance[id] = 5 * time.Minute
		}
		req.RebalanceTimeoutMillis = int32(c.rebalance[id].Milliseconds())
	}
	if s := c.sessionFrom(id); s != c.session {
		c.session = s
		c.SetGroupConfigs(groupID, map[string]string{"consumer.session.timeout.ms": strconv.FormatInt(s.Milliseconds(), 10)})
	}
	resp, err := ask[*kmsg.ConsumerGroupHeartbeatResponse](c, req)
	if err != nil {
		return nil, err
	}
	switch {
	case resp.ErrorCode == kerr.UnknownMemberID.Code:
		return UnknownMember{}, nil
	case resp.ErrorCode == kerr.FencedMemberEpoch.Code:
		return FencedEpoch{}, nil
	case resp.ErrorCode != 0:
		return nil, kerr.ErrorForCode(resp.ErrorCode)
	case resp.MemberID == nil || *resp.MemberID != memberID(id):
		return nil, fmt.Errorf("a response without the member %s", memberID(id))
	case resp.MemberEpoch == -1:
		return Left{}, nil
	case resp.Assignment == nil:
		return Accepted{Epoch: int(resp.MemberEpoch)}, nil
	}
	var ps spec.Set[Partition]
	for _, t := range resp.Assignment.Topics {
		n, ok := c.ids[t.TopicID]
		if !ok {
			return nil, fmt.Errorf("an assignment with the unknown topic %x", t.TopicID)
		}
		if err := add(&ps, n, t.Partitions); err != nil {
			return nil, err
		}
	}
	return Accepted{int(resp.MemberEpoch), PartitionSet{ps}}, nil
}

// add puts partitions into a set. It is a mistake of the coordinator to name one twice, and the set would not show that.
func add(ps *spec.Set[Partition], topic int, parts []int32) error {
	for _, i := range parts {
		p := Partition{topic, int(i)}
		if ps.Has(p) {
			return fmt.Errorf("partition %v is there twice", p)
		}
		ps.Add(p)
	}
	return nil
}

// shown is a member as kfake shows it: all that it holds, and without what it must give up. It does not show Previous and Phase. The state of the group and the next answers depend on them.
type shown struct {
	Epoch                   int
	Topics                  spec.Set[int]
	Target, Holds, Assigned spec.Set[Partition]
}

func (c *cluster) Same(want *Kafka) error {
	req := kmsg.NewPtrConsumerGroupDescribeRequest()
	req.Groups = []string{groupID}
	resp, err := ask[*kmsg.ConsumerGroupDescribeResponse](c, req)
	if err != nil {
		return err
	}
	g := resp.Groups[0]
	if want.Status() == NoGroup {
		if g.ErrorCode != kerr.GroupIDNotFound.Code {
			return fmt.Errorf("there is a group: %+v", g)
		}
		return nil
	}
	if err := kerr.ErrorForCode(g.ErrorCode); err != nil {
		return err
	}
	if epoch := int32(want.Group.Epoch); g.State != string(want.Status()) || g.Epoch != epoch || g.AssignmentEpoch != epoch {
		return fmt.Errorf("the group is %s at epoch %d with a target of epoch %d, want %s at %d", g.State, g.Epoch, g.AssignmentEpoch, want.Status(), epoch)
	}

	var got, wanted spec.Map[int, shown]
	// kfake does not show the partitions of topics that are deleted.
	existing := func(ps spec.Set[Partition]) spec.Set[Partition] {
		return spec.Filter(ps, func(p Partition) bool { return want.Counts.At(p.Topic) > 0 })
	}
	for id := range want.Group.Members.Keys().All() {
		m := want.Group.Members.At(id)
		wanted.Set(id, shown{m.Epoch, m.Topics, existing(m.Target), existing(m.holds()), existing(m.Assigned)})
	}
	for _, m := range g.Members {
		s := shown{Epoch: int(m.MemberEpoch)}
		for _, t := range m.SubscribedTopics {
			if s.Topics.Has(number(t)) {
				return fmt.Errorf("%s has %s twice", m.MemberID, t)
			}
			s.Topics.Add(number(t))
		}
		for _, t := range m.TargetAssignment.TopicPartitions {
			if err := add(&s.Target, number(t.Topic), t.Partitions); err != nil {
				return fmt.Errorf("the target of %s: %w", m.MemberID, err)
			}
		}
		for _, t := range m.Assignment.TopicPartitions {
			if err := add(&s.Holds, number(t.Topic), t.Partitions); err != nil {
				return fmt.Errorf("the assignment of %s: %w", m.MemberID, err)
			}
		}
		if got.Has(number(m.MemberID)) {
			return errors.New(m.MemberID + " is there twice")
		}
		got.Set(number(m.MemberID), s)
	}
	for _, m := range c.GroupInfo(groupID).Members {
		id := number(m.MemberID)
		if !got.Has(id) {
			return errors.New("the group has the member " + m.MemberID + ", and does not show it")
		}
		s := got.At(id)
		for topic, ps := range m.Assignment {
			if err := add(&s.Assigned, number(topic), ps); err != nil {
				return fmt.Errorf("what %s has: %w", m.MemberID, err)
			}
		}
		got.Set(id, s)
	}
	if got != wanted {
		return fmt.Errorf("the members are %v, want %v", got, wanted)
	}
	return nil
}

func TestCoordinator(t *testing.T) {
	// In the first one, this makes every call in every state. The second one is too large for that.
	for _, setting := range []string{"one topic", "two topics"} {
		t.Run(setting, func(t *testing.T) {
			modeltest.Runs(t, ".", setting, func(t *testing.T, steps []modeltest.Step[*Kafka]) {
				// In a bubble, time only goes on when nothing else happens, and waiting costs nothing.
				synctest.Test(t, func(t *testing.T) { modeltest.Replay(t, steps, newCluster(t, steps)) })
			})
		})
	}
}
