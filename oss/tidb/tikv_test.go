package tidb

import (
	"cmp"
	"context"
	"fmt"
	"maps"
	"math"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/pingcap/kvproto/pkg/kvrpcpb"
	"github.com/pingcap/log"
	"github.com/tikv/client-go/v2/testutils"
	"github.com/tikv/client-go/v2/tikvrpc"
	"github.com/ymmt2005/goint/mbt"
	"go.uber.org/zap"
)

// lock, record and state are what the spec says about the server. request is what a client sends.
type lock struct {
	Kind      mbt.Variant `json:"kind"`
	Start     uint64      `json:"start"`
	Primary   string      `json:"primary"`
	ForUpdate uint64      `json:"forUpdate"`
	MinCommit uint64      `json:"minCommit"`
}

type record struct {
	Kind  mbt.Variant `json:"kind"`
	Start uint64      `json:"start"`
	Time  uint64      `json:"time"`
}

type edge struct {
	Waiter uint64 `json:"waiter"`
	Holder uint64 `json:"holder"`
}

type state struct {
	Locks   map[string]lock     `json:"locks"`
	Records map[string][]record `json:"records"`
	Answer  mbt.Variant         `json:"answer"`
	// Only the answer Deadlock shows this.
	WaitsFor []edge `json:"waitsFor"`
	clients
}

// clients is the part of the state that the server does not know. The requests come with the steps.
type clients struct {
	Now      any `json:"now"`
	Clients  any `json:"clients"`
	Requests any `json:"requests"`
}

type request struct {
	Kind        mbt.Variant `json:"kind"`
	Start       uint64      `json:"start"`
	Primary     string      `json:"primary"`
	Key         string      `json:"key"`
	ForUpdate   uint64      `json:"forUpdate"`
	Commit      uint64      `json:"commit"`
	Caller      uint64      `json:"caller"`
	Pessimistic bool        `json:"pessimistic"`
}

// The locks live as long as those of a real client, in milliseconds. A prewrite must not make the time of a pessimistic lock shorter.
const (
	pessimisticTTL = 20000
	prewriteTTL    = 3000
)

// The times of the spec are small numbers, so their physical part is 0. This one is later than the end of every lock. The client uses it, too, for a lock that has to go.
const muchLater = math.MaxUint64

// store is the mock of TiKV with a region for each key.
type store struct {
	client  *testutils.MockClient
	addr    string
	regions map[string]kvrpcpb.Context
	// ttl has how long the locks of each transaction live.
	ttl map[uint64]uint64
}

func newStore(keys []string) (*store, error) {
	client, cluster, pd, err := testutils.NewMockTiKV("", nil)
	if err != nil {
		return nil, err
	}
	pd.Close()
	var splits [][]byte
	for _, k := range keys[1:] {
		splits = append(splits, []byte(k))
	}
	id, regions, _ := testutils.BootstrapWithMultiRegions(cluster, splits...)
	s := &store{client: client, addr: fmt.Sprintf("store%d", id), regions: map[string]kvrpcpb.Context{}, ttl: map[uint64]uint64{}}
	for i, k := range keys {
		region, _ := cluster.GetRegion(regions[i])
		s.regions[k] = kvrpcpb.Context{RegionId: region.Id, RegionEpoch: region.RegionEpoch, Peer: region.Peers[0]}
	}
	return s, nil
}

// send makes a call at the region of a key. T is the type of the response.
func send[T any](s *store, key string, kind tikvrpc.CmdType, req any) (T, error) {
	var none T
	resp, err := s.client.SendRequest(context.Background(), s.addr, tikvrpc.NewRequest(kind, req, s.regions[key]), 0)
	if err != nil {
		return none, err
	}
	if e, err := resp.GetRegionError(); err != nil || e != nil {
		return none, fmt.Errorf("region of %s: %v, %w", key, e, err)
	}
	return resp.Resp.(T), nil
}

// value is what a transaction writes.
func value(start uint64) string { return fmt.Sprintf("by %d", start) }

func op(kind mbt.Variant) kvrpcpb.Op {
	return map[mbt.Variant]kvrpcpb.Op{"Pessimistic": kvrpcpb.Op_PessimisticLock, "Prewritten": kvrpcpb.Op_Put, "Put": kvrpcpb.Op_Put, "Rollback": kvrpcpb.Op_Rollback}[kind]
}

func newest(rs []record) record {
	return slices.MaxFunc(rs, func(a, b record) int { return cmp.Compare(a.Time, b.Time) })
}

// refusal names an error of the server, and compares its details with the state after the step, which has the lock or the record that it is about.
func (s *store) refusal(e *kvrpcpb.KeyError, r request, want state) (mbt.Variant, error) {
	l := want.Locks[r.Key]
	switch {
	case e.Locked != nil:
		ttl := s.ttl[l.Start]
		if r.Kind == "Prewrite" && r.ForUpdate > 0 {
			// The server says so that the lock has to go.
			ttl = 0
		}
		return "Locked", s.sameLock(e.Locked, r.Key, l, ttl)
	case e.Deadlock != nil:
		// It also has a hash of the key that the other one waits for. The spec does not know which one that is.
		if e.Deadlock.LockTs != l.Start || string(e.Deadlock.LockKey) != r.Key {
			return "", fmt.Errorf("deadlock %v, want %s with %+v", e.Deadlock, r.Key, l)
		}
		return "Deadlock", nil
	case e.Conflict != nil:
		if len(want.Records[r.Key]) == 0 {
			return "", fmt.Errorf("conflict %v without a record", e.Conflict)
		}
		c, n := e.Conflict, newest(want.Records[r.Key])
		if string(c.Key) != r.Key || c.ConflictTs != n.Start || c.ConflictCommitTs != n.Time || c.StartTs != max(r.Start, r.ForUpdate) {
			return "", fmt.Errorf("conflict %v, want %s with %+v", c, r.Key, n)
		}
		return "Conflict", nil
	case e.CommitTsExpired != nil:
		x := e.CommitTsExpired
		if string(x.Key) != r.Key || x.StartTs != r.Start || x.AttemptedCommitTs != r.Commit || x.MinCommitTs != l.MinCommit {
			return "", fmt.Errorf("too early %v, want %s with %+v", x, r.Key, l)
		}
		return "TooEarly", nil
	case strings.Contains(e.Abort, "already rolled back"):
		return "RolledBack", nil
	case strings.Contains(e.Abort, "pessimistic lock not found"):
		return "NoPessimisticLock", nil
	case strings.Contains(e.Retryable, "txn not found"):
		return "NotFound", nil
	}
	return "", fmt.Errorf("unknown error %v", e)
}

func (s *store) sameLock(got *kvrpcpb.LockInfo, key string, want lock, ttl uint64) error {
	var size uint64
	if want.Kind == "Prewritten" {
		size = 1
	}
	if string(got.Key) != key || got.LockVersion != want.Start || string(got.PrimaryLock) != want.Primary || got.LockType != op(want.Kind) || got.LockForUpdateTs != want.ForUpdate ||
		got.LockTtl != ttl || got.TxnSize != size {
		return fmt.Errorf("lock %v, want %s with %+v and ttl %d", got, key, want, ttl)
	}
	return nil
}

// read says which commit wrote what a client got.
func read(got []byte, commit uint64, rs []record) (mbt.Variant, error) {
	want := ""
	for _, r := range rs {
		if r.Time == commit && r.Kind == "Put" {
			want = value(r.Start)
		}
	}
	if string(got) != want {
		return "", fmt.Errorf("value %q of the commit at %d, want %q", got, commit, want)
	}
	return mbt.Variant(fmt.Sprintf("Value(%d)", commit)), nil
}

func (s *store) prewrite(key, primary string, start, forUpdate uint64) (*kvrpcpb.PrewriteResponse, error) {
	req := &kvrpcpb.PrewriteRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: []byte(key), Value: []byte(value(start))}},
		PrimaryLock:  []byte(primary),
		StartVersion: start, ForUpdateTs: forUpdate, MinCommitTs: max(start, forUpdate) + 1,
		LockTtl: prewriteTTL, TxnSize: 1,
		PessimisticActions: []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_SKIP_PESSIMISTIC_CHECK},
	}
	if forUpdate > 0 {
		req.PessimisticActions[0] = kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK
	}
	return send[*kvrpcpb.PrewriteResponse](s, key, tikvrpc.CmdPrewrite, req)
}

func (s *store) commit(key string, start, commit uint64) (*kvrpcpb.CommitResponse, error) {
	return send[*kvrpcpb.CommitResponse](s, key, tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{Keys: [][]byte{[]byte(key)}, StartVersion: start, CommitVersion: commit})
}

// step makes a call, and returns the answer as the spec has it.
func (s *store) step(step mbt.Step, want state) (mbt.Variant, error) {
	switch step.Action {
	case "begin", "sendPrewrites", "sendCommit":
		// The server gets the requests later.
		return "Nothing", nil
	case "read", "lock", "prewrite", "commit":
		var d struct {
			R request `json:"r"`
			// Only the spec has clients. What one does with the answer shows in the requests that come later.
			HeardBy string `json:"heardBy"`
		}
		if err := step.With(&d); err != nil {
			return "", err
		}
		return s.handle(d.R, want)
	case "check":
		var d struct {
			R       request `json:"r"`
			Expired bool    `json:"expired"`
		}
		if err := step.With(&d); err != nil {
			return "", err
		}
		return s.check(d.R, d.Expired)
	case "resolve":
		var d struct {
			R   request `json:"r"`
			Key string  `json:"key"`
		}
		if err := step.With(&d); err != nil {
			return "", err
		}
		resp, err := send[*kvrpcpb.ResolveLockResponse](s, d.Key, tikvrpc.CmdResolveLock, &kvrpcpb.ResolveLockRequest{StartVersion: d.R.Start, CommitVersion: d.R.Commit})
		if err != nil || resp.Error != nil {
			return "", fmt.Errorf("resolve: %v, %w", resp, err)
		}
		return "Done", nil
	}
	return "", fmt.Errorf("unknown step %v", step)
}

func (s *store) handle(r request, want state) (mbt.Variant, error) {
	switch r.Kind {
	case "Read":
		resp, err := send[*kvrpcpb.GetResponse](s, r.Key, tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: []byte(r.Key), Version: r.Start, NeedCommitTs: true})
		if err != nil {
			return "", err
		}
		if resp.Error != nil {
			return s.refusal(resp.Error, r, want)
		}
		return read(resp.Value, resp.CommitTs, want.Records[r.Key])
	case "Lock":
		s.ttl[r.Start] = pessimisticTTL
		resp, err := send[*kvrpcpb.PessimisticLockResponse](s, r.Key, tikvrpc.CmdPessimisticLock, &kvrpcpb.PessimisticLockRequest{
			Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: []byte(r.Key)}},
			PrimaryLock:  []byte(r.Primary),
			StartVersion: r.Start, ForUpdateTs: r.ForUpdate, MinCommitTs: r.ForUpdate + 1,
			LockTtl: pessimisticTTL, ReturnValues: true,
			// Do not wait, which the mock does by sleeping.
			WaitTimeout: -1,
		})
		if err != nil {
			return "", err
		}
		if len(resp.Errors) > 0 {
			return s.refusal(resp.Errors[0], r, want)
		}
		if len(resp.Values) != 1 || len(resp.NotFounds) != 1 || resp.NotFounds[0] != (len(resp.Values[0]) == 0) {
			return "", fmt.Errorf("lock: %v", resp)
		}
		// The response does not have the time of the commit, so look for the value.
		var commit uint64
		for _, x := range want.Records[r.Key] {
			if x.Kind == "Put" && value(x.Start) == string(resp.Values[0]) {
				commit = x.Time
			}
		}
		return read(resp.Values[0], commit, want.Records[r.Key])
	case "Prewrite":
		if r.ForUpdate == 0 {
			s.ttl[r.Start] = prewriteTTL
		}
		resp, err := s.prewrite(r.Key, r.Primary, r.Start, r.ForUpdate)
		if err != nil {
			return "", err
		}
		if len(resp.Errors) > 0 {
			return s.refusal(resp.Errors[0], r, want)
		}
		return "Done", nil
	case "Commit":
		resp, err := s.commit(r.Key, r.Start, r.Commit)
		if err != nil {
			return "", err
		}
		if resp.Error != nil {
			return s.refusal(resp.Error, r, want)
		}
		return "Done", nil
	}
	return "", fmt.Errorf("unknown request %+v", r)
}

func (s *store) check(r request, expired bool) (mbt.Variant, error) {
	now := r.Caller
	if expired {
		now = muchLater
	}
	resp, err := send[*kvrpcpb.CheckTxnStatusResponse](s, r.Key, tikvrpc.CmdCheckTxnStatus, &kvrpcpb.CheckTxnStatusRequest{
		PrimaryKey: []byte(r.Key), LockTs: r.Start, CallerStartTs: r.Caller, CurrentTs: now, RollbackIfNotExist: true, ResolvingPessimisticLock: r.Pessimistic,
	})
	if err != nil {
		return "", err
	}
	if resp.Error != nil {
		return "", fmt.Errorf("check: %v", resp.Error)
	}
	type status struct {
		ttl, commit uint64
		action      kvrpcpb.Action
	}
	got := status{resp.LockTtl, resp.CommitVersion, resp.Action}
	if got.commit > 0 && got == (status{commit: got.commit}) {
		return mbt.Variant(fmt.Sprintf("Committed(%d)", got.commit)), nil
	}
	answers := map[status]mbt.Variant{
		{ttl: s.ttl[r.Start], action: kvrpcpb.Action_MinCommitTSPushed}: "Alive",
		{action: kvrpcpb.Action_TTLExpireRollback}:                      "Expired",
		{action: kvrpcpb.Action_TTLExpirePessimisticRollback}:           "ExpiredPessimistic",
		{action: kvrpcpb.Action_NoAction}:                               "WasRolledBack",
		{action: kvrpcpb.Action_LockNotExistRollback}:                   "NowRolledBack",
		{action: kvrpcpb.Action_LockNotExistDoNothing}:                  "NothingToDo",
	}
	if a, ok := answers[got]; ok {
		return a, nil
	}
	return "", fmt.Errorf("check: unknown answer %+v", got)
}

// compare looks at each key. last says that no step follows.
func (s *store) compare(want state, last bool) error {
	for _, key := range slices.Sorted(maps.Keys(want.Records)) {
		resp, err := send[*kvrpcpb.MvccGetByKeyResponse](s, key, tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: []byte(key)})
		if err != nil || resp.Error != "" || resp.Info == nil {
			return fmt.Errorf("key %s: %v, %w", key, resp, err)
		}
		if err := sameRecords(resp.Info, want.Records[key]); err != nil {
			return fmt.Errorf("key %s: %w", key, err)
		}
		l, locked := want.Locks[key]
		if got := resp.Info.Lock; !locked || got == nil {
			if locked || got != nil {
				return fmt.Errorf("key %s: lock %v, want %+v", key, got, l)
			}
			continue
		}
		if err := s.compareLock(key, resp.Info.Lock, l, last || len(want.WaitsFor) == 0); err != nil {
			return fmt.Errorf("key %s: %w", key, err)
		}
	}
	return nil
}

func sameRecords(got *kvrpcpb.MvccInfo, want []record) error {
	want = slices.SortedFunc(slices.Values(want), func(a, b record) int { return cmp.Compare(b.Time, a.Time) })
	same := len(got.Writes) == len(want) && len(got.Values) == len(want)
	for i := 0; same && i < len(want); i++ {
		w, v, text := got.Writes[i], got.Values[i], ""
		if want[i].Kind == "Put" {
			text = value(want[i].Start)
		}
		same = w.Type == op(want[i].Kind) && w.StartTs == want[i].Start && w.CommitTs == want[i].Time && string(w.ShortValue) == text && v.StartTs == w.StartTs && string(v.Value) == text
	}
	if !same {
		return fmt.Errorf("records %v, want %+v", got.Writes, want)
	}
	return nil
}

func (s *store) compareLock(key string, got *kvrpcpb.MvccLock, want lock, askLimit bool) error {
	text := ""
	if want.Kind == "Prewritten" {
		text = value(want.Start)
	}
	if got.Type != op(want.Kind) || got.StartTs != want.Start || string(got.Primary) != want.Primary || string(got.ShortValue) != text {
		return fmt.Errorf("lock %v, want %+v", got, want)
	}
	// The rest shows only in refusals. This prewrite of nobody changes nothing, since there is a lock.
	probe, err := s.prewrite(key, key, muchLater-1, 0)
	if err != nil || len(probe.Errors) != 1 || probe.Errors[0].Locked == nil {
		return fmt.Errorf("a prewrite of another transaction: %v, %w, want %+v", probe, err, want)
	}
	if err := s.sameLock(probe.Errors[0].Locked, key, want, s.ttl[want.Start]); err != nil {
		return err
	}
	// So does a commit at time 0, if there is a limit. But the engine then forgets for whom this transaction waits, so ask only if nobody waits, or at the end.
	if want.MinCommit == 0 || !askLimit {
		return nil
	}
	resp, err := s.commit(key, want.Start, 0)
	if err != nil || resp.Error == nil || resp.Error.CommitTsExpired == nil || resp.Error.CommitTsExpired.MinCommitTs != want.MinCommit {
		return fmt.Errorf("a commit at time 0: %v, %w, want %+v", resp, err, want)
	}
	return nil
}

func TestTiKV(t *testing.T) {
	log.ReplaceGlobals(zap.NewNop(), &log.ZapProperties{})
	var source mbt.Source = mbt.Spec{File: "tikv.qnt", Module: "test4"}
	if f := os.Getenv("HISTORIES"); f != "" {
		source = mbt.File(f)
	}
	for i, h := range mbt.Histories[state](t, source) {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			s, err := newStore(slices.Sorted(maps.Keys(h.States[0].Records)))
			if err != nil {
				t.Fatal(err)
			}
			defer s.client.Close()
			at := 0
			h.Replay(t, func(n int) error {
				at = n
				want := h.States[n]
				got, err := s.step(h.Steps[n], want)
				if err == nil && got != want.Answer {
					err = fmt.Errorf("answer %s, want %s", got, want.Answer)
				}
				return err
			}, func(want state) error { return s.compare(want, at == len(h.States)-1) })
		})
	}
}
