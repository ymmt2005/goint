package kafka

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/binary"
	"fmt"
	"io"
	"net"
	"os"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"
	"testing/synctest"
	"time"

	"github.com/twmb/franz-go/pkg/kerr"
	"github.com/twmb/franz-go/pkg/kfake"
	"github.com/twmb/franz-go/pkg/kmsg"
	"github.com/ymmt2005/goint/mbt"
)

// The types are those of the spec.
type member struct {
	Epoch int32 `json:"epoch"`
	// kfake does not show Previous and Phase. The state of the group and the next answers depend on them.
	Previous int32       `json:"previous"`
	Phase    mbt.Variant `json:"phase"`
	Topics   []int       `json:"topics"`
	Target   []int       `json:"target"`
	Assigned []int       `json:"assigned"`
	Revoking []int       `json:"revoking"`
}

type group struct {
	Epoch   int32          `json:"epoch"`
	Members map[int]member `json:"members"`
}

type state struct {
	Topics  map[int]int `json:"topics"`
	Group   group       `json:"group"`
	Clients any         `json:"clients"` // only the model has them: the steps say what they send
	Status  mbt.Variant `json:"status"`
	Answer  mbt.Variant `json:"answer"`
}

type request struct {
	Epoch  int32       `json:"epoch"`
	Topics mbt.Variant `json:"topics"`
	Owns   mbt.Variant `json:"owns"`
	Full   bool        `json:"full"`
}

// field returns the value of a Field of the spec, or nil for Same.
func field(v mbt.Variant) ([]int, error) {
	if v == "Same" {
		return nil, nil
	}
	set := []int{}
	err := v.Decode(&set)
	return set, err
}

// call is a step of the spec with its data.
type call struct {
	action string
	// What a member sends. topics and owns are nil if the request does not have them.
	member       int
	epoch        int32
	topics, owns []int
	full         bool
	// What happens to a topic.
	topic, count int
}

func read(s mbt.Step) (call, error) {
	c := call{action: s.Action}
	switch s.Action {
	case "join":
		var d struct {
			M     int   `json:"m"`
			Wants []int `json:"wants"`
		}
		err := s.With(&d)
		c.member, c.topics, c.owns, c.full = d.M, d.Wants, []int{}, true
		return c, err
	case "heartbeat":
		var d struct {
			M       int     `json:"m"`
			Request request `json:"request"`
			Knows   []int   `json:"knows"`
		}
		if err := s.With(&d); err != nil {
			return c, err
		}
		c.member, c.epoch, c.full = d.M, d.Request.Epoch, d.Request.Full
		var err error
		if c.topics, err = field(d.Request.Topics); err != nil {
			return c, err
		}
		c.owns, err = field(d.Request.Owns)
		return c, err
	case "leave", "sessionTimeout", "rebalanceTimeout":
		var d struct {
			M int `json:"m"`
		}
		err := s.With(&d)
		c.member, c.epoch = d.M, -1 // the epoch of a request to leave
		return c, err
	case "createTopic", "addPartitions":
		var d struct {
			T     int `json:"t"`
			Count int `json:"count"`
		}
		err := s.With(&d)
		c.topic, c.count = d.T, d.Count
		return c, err
	case "deleteTopic":
		var d struct {
			T int `json:"t"`
		}
		err := s.With(&d)
		c.topic = d.T
		return c, err
	}
	return c, fmt.Errorf("unknown step %v", s)
}

const groupID = "g"

func topicName(t int) string { return "topic-" + strconv.Itoa(t) }
func memberID(m int) string  { return "member-" + strconv.Itoa(m) }
func number(name string) int {
	n, _ := strconv.Atoi(name[strings.LastIndexByte(name, '-')+1:])
	return n
}
func names(topics []int) []string {
	s := []string{}
	for _, t := range topics {
		s = append(s, topicName(t))
	}
	return s
}

// risingIDs makes each topic ID higher than the one before, as the spec has it: kfake takes 16 random bytes for it, and its assignor uses their order.
type risingIDs struct{ last uint64 }

func (r *risingIDs) Read(p []byte) (int, error) {
	clear(p)
	for b := range slices.Chunk(p, 16) {
		r.last++
		if len(b) == 16 {
			binary.BigEndian.PutUint64(b, r.last)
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

type cluster struct {
	*kfake.Cluster
	conn   net.Conn
	format *kmsg.RequestFormatter
	sent   int32

	calls  []call
	states []state

	ids    map[[16]byte]int
	lastID [16]byte
	// What the coordinator uses now for the time without a heartbeat, and for each member the time to give up partitions.
	session   time.Duration
	rebalance map[int]time.Duration
	answer    *kmsg.ConsumerGroupHeartbeatResponse // nil if the last step was no request
}

func newCluster(calls []call, states []state) (*cluster, error) {
	var network kfake.VirtualNetwork
	k, err := kfake.NewCluster(kfake.NumBrokers(1), kfake.ListenFn(network.Listen))
	if err != nil {
		return nil, err
	}
	c := &cluster{Cluster: k, format: kmsg.NewRequestFormatter(), calls: calls, states: states, ids: map[[16]byte]int{}, rebalance: map[int]time.Duration{}}
	c.conn, err = network.DialContext(context.Background(), "tcp", k.ListenAddrs()[0])
	if err != nil {
		return c, err
	}
	for t := 1; t <= 9; t++ {
		if n := states[0].Topics[t]; n > 0 {
			if err := c.createTopic(t, n); err != nil {
				return c, err
			}
		}
	}
	return c, nil
}

func (c *cluster) close() {
	if c.conn != nil {
		c.conn.Close()
	}
	c.Close()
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

func (c *cluster) createTopic(t, count int) error {
	if err := c.CreateTopic(topicName(t), int32(count), nil); err != nil {
		return err
	}
	id := c.TopicInfo(topicName(t)).TopicID
	if bytes.Compare(id[:], c.lastID[:]) <= 0 {
		return fmt.Errorf("the ID of topic %d is not the highest", t)
	}
	c.ids[id], c.lastID = t, id
	return nil
}

func (c *cluster) addPartitions(t, count int) error {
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

// has says whether the member is in the group after step n.
func (c *cluster) has(n, m int) bool {
	_, ok := c.states[n].Group.Members[m]
	return ok
}

// until is the time from step n to a step in the future. If something must run out there, it does so before the step, and else after it.
func until(n, end int, runsOut bool) time.Duration {
	d := time.Duration(end-n) * tick
	if runsOut {
		return d - tick/2
	}
	return d + tick/2
}

// sessionFrom is how long the coordinator must wait for the member after its request in step n: until its session runs out, or just longer than until its next request.
// So a timer that goes on although it should not shows up in the next steps. A request that is refused does not start the time again. If it does, the time is too long.
func (c *cluster) sessionFrom(n, m int) time.Duration {
	if c.states[n].Answer.Name() != "Accepted" {
		return time.Hour
	}
	for i := n + 1; i < len(c.calls); i++ {
		if x := c.calls[i]; x.member == m {
			switch x.action {
			case "sessionTimeout":
				return until(n, i, true)
			case "heartbeat":
				if c.states[i].Answer.Name() == "Accepted" {
					return until(n, i, false)
				}
			default:
				return until(n, i, false)
			}
		}
	}
	return until(n, len(c.calls), false)
}

// startsRevoking says whether step n tells the member to give up more partitions. Then its time for that starts.
func (c *cluster) startsRevoking(n, m int) bool {
	x := c.calls[n]
	return x.member == m && (x.action == "heartbeat" || x.action == "join") && len(c.states[n].Group.Members[m].Revoking) > 0 &&
		len(c.states[n].Group.Members[m].Assigned) < len(c.states[n-1].Group.Members[m].Assigned)
}

// rebalanceFrom is like sessionFrom, for the time to give up partitions.
func (c *cluster) rebalanceFrom(n, m int) time.Duration {
	for i := n + 1; i < len(c.calls); i++ {
		if c.calls[i].action == "rebalanceTimeout" && c.calls[i].member == m {
			return until(n, i, true)
		}
		if len(c.states[i].Group.Members[m].Revoking) == 0 || c.startsRevoking(i, m) {
			return until(n, i, false)
		}
	}
	return until(n, len(c.calls), false)
}

// request sends what the member sends in step n.
func (c *cluster) request(n int) error {
	x := c.calls[n]
	m := x.member
	req := kmsg.NewPtrConsumerGroupHeartbeatRequest()
	req.Group, req.MemberID, req.MemberEpoch = groupID, memberID(m), x.epoch
	if x.topics != nil {
		req.SubscribedTopicNames = names(x.topics)
	}
	if x.owns != nil {
		req.Topics = []kmsg.ConsumerGroupHeartbeatRequestTopic{}
		for id, t := range c.ids {
			rt := kmsg.NewConsumerGroupHeartbeatRequestTopic()
			rt.TopicID = id
			for _, p := range x.owns {
				if p/10 == t {
					rt.Partitions = append(rt.Partitions, int32(p%10))
				}
			}
			if len(rt.Partitions) > 0 {
				req.Topics = append(req.Topics, rt)
			}
		}
	}
	// A client can change its time to give up partitions with each request. The other time is a setting of the group.
	if c.startsRevoking(n, m) && c.rebalance[m] != c.rebalanceFrom(n, m) {
		c.rebalance[m] = c.rebalanceFrom(n, m)
		req.RebalanceTimeoutMillis = int32(c.rebalance[m].Milliseconds())
	} else if x.full {
		if c.rebalance[m] == 0 {
			c.rebalance[m] = 5 * time.Minute
		}
		req.RebalanceTimeoutMillis = int32(c.rebalance[m].Milliseconds())
	}
	if s := c.sessionFrom(n, m); s != c.session {
		c.session = s
		c.SetGroupConfigs(groupID, map[string]string{"consumer.session.timeout.ms": strconv.FormatInt(s.Milliseconds(), 10)})
	}
	resp, err := ask[*kmsg.ConsumerGroupHeartbeatResponse](c, req)
	if err != nil {
		return err
	}
	c.answer = resp
	if resp.ErrorCode == 0 && (resp.MemberID == nil || *resp.MemberID != memberID(m)) {
		return fmt.Errorf("a response without the member %s", memberID(m))
	}
	return nil
}

func (c *cluster) take(n int) error {
	time.Sleep(tick)
	c.answer = nil
	switch x := c.calls[n]; x.action {
	case "join", "heartbeat", "leave":
		return c.request(n)
	case "sessionTimeout", "rebalanceTimeout":
		return nil // The time has run out while this step has waited.
	case "createTopic":
		return c.createTopic(x.topic, x.count)
	case "addPartitions":
		return c.addPartitions(x.topic, x.count)
	case "deleteTopic":
		return c.DeleteTopic(topicName(x.topic))
	}
	return fmt.Errorf("unknown step %v", c.calls[n])
}

// partitions returns the numbers that the partitions of a topic have in the spec.
func partitions(t int, parts []int32) (ps []int) {
	for _, p := range parts {
		ps = append(ps, 10*t+int(p))
	}
	return ps
}

// response is what the coordinator has answered: the name in the spec, and the data of an Accepted.
type response struct {
	name       string
	epoch      int32
	assignment []int // nil if the response has none
}

func wantedResponse(v mbt.Variant) (response, error) {
	r := response{name: v.Name()}
	if r.name != "Accepted" {
		return r, nil
	}
	var a struct {
		Epoch      int32       `json:"epoch"`
		Assignment mbt.Variant `json:"assignment"`
	}
	if err := v.Decode(&a); err != nil {
		return r, err
	}
	set, err := field(a.Assignment)
	r.epoch, r.assignment = a.Epoch, set
	return r, err
}

func (c *cluster) response() (response, error) {
	switch r := c.answer; {
	case r == nil:
		return response{name: "Nothing"}, nil
	case r.ErrorCode == kerr.UnknownMemberID.Code:
		return response{name: "UnknownMember"}, nil
	case r.ErrorCode == kerr.FencedMemberEpoch.Code:
		return response{name: "FencedEpoch"}, nil
	case r.ErrorCode != 0:
		return response{}, kerr.ErrorForCode(r.ErrorCode)
	case r.MemberEpoch == -1:
		return response{name: "Left"}, nil
	case r.Assignment == nil:
		return response{name: "Accepted", epoch: r.MemberEpoch}, nil
	}
	var ps []int
	for _, t := range c.answer.Assignment.Topics {
		n, ok := c.ids[t.TopicID]
		if !ok {
			return response{}, fmt.Errorf("an assignment with the unknown topic %x", t.TopicID)
		}
		ps = append(ps, partitions(n, t.Partitions)...)
	}
	return response{name: "Accepted", epoch: c.answer.MemberEpoch, assignment: sorted(ps)}, nil
}

// sorted returns a sorted copy, which is not nil.
func sorted(s []int) []int {
	s = append([]int{}, s...)
	slices.Sort(s)
	return s
}

// existing leaves out the partitions of topics that are deleted, since kfake does not show them.
func (s state) existing(parts ...[]int) []int {
	return sorted(slices.DeleteFunc(slices.Concat(parts...), func(p int) bool { return s.Topics[p/10] <= 0 }))
}

func (c *cluster) compare(want state) error {
	answer, err := c.response()
	if err != nil {
		return err
	}
	wantAnswer, err := wantedResponse(want.Answer)
	if err != nil {
		return err
	}
	if wantAnswer.assignment != nil {
		wantAnswer.assignment = sorted(wantAnswer.assignment)
	}
	if !reflect.DeepEqual(answer, wantAnswer) {
		return fmt.Errorf("the answer is %+v, want %+v", answer, wantAnswer)
	}

	req := kmsg.NewPtrConsumerGroupDescribeRequest()
	req.Groups = []string{groupID}
	resp, err := ask[*kmsg.ConsumerGroupDescribeResponse](c, req)
	if err != nil {
		return err
	}
	g := resp.Groups[0]
	if want.Status == "NoGroup" {
		if g.ErrorCode != kerr.GroupIDNotFound.Code {
			return fmt.Errorf("there is a group: %+v", g)
		}
		return nil
	}
	if err := kerr.ErrorForCode(g.ErrorCode); err != nil {
		return err
	}
	if g.State != string(want.Status) || g.Epoch != want.Group.Epoch || g.AssignmentEpoch != want.Group.Epoch {
		return fmt.Errorf("the group is %s at epoch %d with a target of epoch %d, want %s at %d", g.State, g.Epoch, g.AssignmentEpoch, want.Status, want.Group.Epoch)
	}

	// A member as kfake shows it: all that it holds, and without what it must give up.
	type shown struct {
		Epoch                           int32
		Topics, Target, Holds, Assigned []int
	}
	got, wanted := map[int]shown{}, map[int]shown{}
	for id, m := range want.Group.Members {
		wanted[id] = shown{m.Epoch, sorted(m.Topics), want.existing(m.Target), want.existing(m.Assigned, m.Revoking), want.existing(m.Assigned)}
	}
	assigned := map[string][]int{}
	for _, m := range c.GroupInfo(groupID).Members {
		for topic, ps := range m.Assignment {
			assigned[m.MemberID] = append(assigned[m.MemberID], partitions(number(topic), ps)...)
		}
	}
	for _, m := range g.Members {
		s := shown{Epoch: m.MemberEpoch, Assigned: sorted(assigned[m.MemberID])}
		for _, t := range m.SubscribedTopics {
			s.Topics = append(s.Topics, number(t))
		}
		for _, t := range m.TargetAssignment.TopicPartitions {
			s.Target = append(s.Target, partitions(number(t.Topic), t.Partitions)...)
		}
		for _, t := range m.Assignment.TopicPartitions {
			s.Holds = append(s.Holds, partitions(number(t.Topic), t.Partitions)...)
		}
		s.Topics, s.Target, s.Holds = sorted(s.Topics), sorted(s.Target), sorted(s.Holds)
		got[number(m.MemberID)] = s
	}
	if !reflect.DeepEqual(got, wanted) {
		return fmt.Errorf("the members are %+v, want %+v", got, wanted)
	}
	return nil
}

func TestConsumerGroup(t *testing.T) {
	var source mbt.Source = mbt.Spec{File: "consumergroup.qnt", Module: "m2p34e6"}
	if f := os.Getenv("HISTORIES"); f != "" {
		source = mbt.File(f)
	}
	for i, h := range mbt.Histories[state](t, source) {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			calls := make([]call, len(h.Steps))
			for n := 1; n < len(h.Steps); n++ {
				var err error
				if calls[n], err = read(h.Steps[n]); err != nil {
					t.Fatal(err)
				}
			}
			// In a bubble, time only goes on when nothing else happens, and waiting costs nothing.
			synctest.Test(t, func(t *testing.T) {
				c, err := newCluster(calls, h.States)
				if c != nil {
					defer c.close()
				}
				if err != nil {
					t.Fatal(err)
				}
				h.Replay(t, c.take, c.compare)
			})
		})
	}
}
