package model

import (
	"cmp"
	"context"
	"fmt"
	"math"
	"slices"
	"strings"
	"testing"

	"github.com/pingcap/kvproto/pkg/kvrpcpb"
	"github.com/pingcap/log"
	"github.com/tikv/client-go/v2/testutils"
	"github.com/tikv/client-go/v2/tikvrpc"
	"github.com/ymmt2005/goint/modeltest"
	"github.com/ymmt2005/goint/spec"
	"go.uber.org/zap"
)

// The locks live as long as those of a real client, in milliseconds. A prewrite must not make the time of a pessimistic lock shorter.
const (
	pessimisticTTL = 20000
	prewriteTTL    = 3000
)

// The times of the model are small numbers, so their physical part is 0. This one is later than the end of every lock. The client uses it, too, for a lock that has to go.
const muchLater = math.MaxUint64

// store is the mock of TiKV with a region for each key. It has a method for each action of the model.
type store struct {
	client  *testutils.MockClient
	addr    string
	regions map[string]kvrpcpb.Context
	// ttl has how long the locks of each transaction live.
	ttl map[int]uint64

	steps []modeltest.Step[*TiKV]
	now   int // the step that the store does
}

// next goes on to the next step, and returns the state after it. An error of the server has details about that state.
func (s *store) next() *TiKV {
	s.now++
	return s.steps[s.now].State
}

func newStore(t *testing.T, steps []modeltest.Step[*TiKV]) *store {
	client, cluster, pd, err := testutils.NewMockTiKV("", nil)
	if err != nil {
		t.Fatal(err)
	}
	pd.Close()
	t.Cleanup(func() { client.Close() })
	keys := slices.Collect(steps[0].State.Setting.Keys.All())
	var splits [][]byte
	for _, k := range keys[1:] {
		splits = append(splits, []byte(k))
	}
	id, regions, _ := testutils.BootstrapWithMultiRegions(cluster, splits...)
	s := &store{client: client, addr: fmt.Sprintf("store%d", id), regions: map[string]kvrpcpb.Context{}, ttl: map[int]uint64{}, steps: steps}
	for i, k := range keys {
		region, _ := cluster.GetRegion(regions[i])
		s.regions[k] = kvrpcpb.Context{RegionId: region.Id, RegionEpoch: region.RegionEpoch, Peer: region.Peers[0]}
	}
	return s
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
func value(start int) string { return fmt.Sprintf("by %d", start) }

func writeOp(r Record) kvrpcpb.Op {
	if r.RolledBack {
		return kvrpcpb.Op_Rollback
	}
	return kvrpcpb.Op_Put
}

func lockOp(l Lock) kvrpcpb.Op {
	if l.Prewritten {
		return kvrpcpb.Op_Put
	}
	return kvrpcpb.Op_PessimisticLock
}

// newestFirst has the records of a key as the engine shows them.
func newestFirst(rs spec.Set[Record]) []Record {
	return slices.SortedFunc(rs.All(), func(a, b Record) int { return cmp.Compare(b.Time, a.Time) })
}

// refusal names an error of the server, and compares its details with the state after the step, which has the lock or the record that it is about.
// time is the newest time of the request that the server knows.
func (s *store) refusal(e *kvrpcpb.KeyError, key string, start, time int, ttl uint64) (Answer, error) {
	want := s.steps[s.now].State
	l, rs := want.Locks.At(key), newestFirst(want.Records.At(key))
	switch {
	case e.Locked != nil:
		return Locked, s.sameLock(e.Locked, key, l, ttl)
	case e.Deadlock != nil:
		// It also has a hash of the key that the other one waits for. The model does not know which one that is.
		if e.Deadlock.LockTs != uint64(l.Start) || string(e.Deadlock.LockKey) != key {
			return "", fmt.Errorf("deadlock %v, want %s with %+v", e.Deadlock, key, l)
		}
		return Deadlock, nil
	case e.Conflict != nil:
		if len(rs) == 0 {
			return "", fmt.Errorf("conflict %v without a record", e.Conflict)
		}
		c := e.Conflict
		if string(c.Key) != key || c.ConflictTs != uint64(rs[0].Start) || c.ConflictCommitTs != uint64(rs[0].Time) || c.StartTs != uint64(time) {
			return "", fmt.Errorf("conflict %v, want %s with %+v", c, key, rs[0])
		}
		return Conflict, nil
	case e.CommitTsExpired != nil:
		x := e.CommitTsExpired
		if string(x.Key) != key || x.StartTs != uint64(start) || x.AttemptedCommitTs != uint64(time) || x.MinCommitTs != uint64(l.MinCommit) {
			return "", fmt.Errorf("too early %v, want %s with %+v", x, key, l)
		}
		return TooEarly, nil
	case strings.Contains(e.Abort, "already rolled back"):
		return RolledBack, nil
	case strings.Contains(e.Abort, "pessimistic lock not found"):
		return NoPessimisticLock, nil
	case strings.Contains(e.Retryable, "txn not found"):
		return NotFound, nil
	}
	return "", fmt.Errorf("unknown error %v", e)
}

func (s *store) sameLock(got *kvrpcpb.LockInfo, key string, want Lock, ttl uint64) error {
	var size uint64
	if want.Prewritten {
		size = 1
	}
	if string(got.Key) != key || got.LockVersion != uint64(want.Start) || string(got.PrimaryLock) != want.Primary || got.LockType != lockOp(want) ||
		got.LockForUpdateTs != uint64(want.ForUpdate) || got.LockTtl != ttl || got.TxnSize != size {
		return fmt.Errorf("lock %v, want %s with %+v and ttl %d", got, key, want, ttl)
	}
	return nil
}

// read says which commit wrote what a client got.
func read(got []byte, commit int, rs spec.Set[Record]) (Answer, int, error) {
	want := ""
	for r := range rs.All() {
		if r.Time == commit && !r.RolledBack {
			want = value(r.Start)
		}
	}
	if string(got) != want {
		return "", 0, fmt.Errorf("value %q of the commit at %d, want %q", got, commit, want)
	}
	return Value, commit, nil
}

func (s *store) prewrite(key, primary string, start, forUpdate uint64) (*kvrpcpb.PrewriteResponse, error) {
	req := &kvrpcpb.PrewriteRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: []byte(key), Value: []byte(value(int(start)))}},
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

func (s *store) commit(key string, start, commit int) (*kvrpcpb.CommitResponse, error) {
	return send[*kvrpcpb.CommitResponse](s, key, tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{Keys: [][]byte{[]byte(key)}, StartVersion: uint64(start), CommitVersion: uint64(commit)})
}

// ----- The actions of the model -----

// The server gets the requests of a client later. What a client does with an answer shows in the requests that come later, too, so nothing here looks at heardBy.

func (s *store) Begin(string) error         { s.next(); return nil }
func (s *store) SendPrewrites(string) error { s.next(); return nil }
func (s *store) SendCommit(string) error    { s.next(); return nil }

func (s *store) Read(r Read, _ string) (Answer, int, error) {
	want := s.next()
	resp, err := send[*kvrpcpb.GetResponse](s, r.Key, tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: []byte(r.Key), Version: uint64(r.Start), NeedCommitTs: true})
	if err != nil {
		return "", 0, err
	}
	if resp.Error != nil {
		answer, err := s.refusal(resp.Error, r.Key, r.Start, r.Start, s.ttl[want.Locks.At(r.Key).Start])
		return answer, 0, err
	}
	return read(resp.Value, int(resp.CommitTs), want.Records.At(r.Key))
}

func (s *store) Lock(r LockKey, _ string) (Answer, int, error) {
	want := s.next()
	s.ttl[r.Start] = pessimisticTTL
	resp, err := send[*kvrpcpb.PessimisticLockResponse](s, r.Key, tikvrpc.CmdPessimisticLock, &kvrpcpb.PessimisticLockRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: []byte(r.Key)}},
		PrimaryLock:  []byte(r.Primary),
		StartVersion: uint64(r.Start), ForUpdateTs: uint64(r.ForUpdate), MinCommitTs: uint64(r.ForUpdate + 1),
		LockTtl: pessimisticTTL, ReturnValues: true,
		// Do not wait, which the mock does by sleeping.
		WaitTimeout: -1,
	})
	if err != nil {
		return "", 0, err
	}
	if len(resp.Errors) > 0 {
		answer, err := s.refusal(resp.Errors[0], r.Key, r.Start, r.ForUpdate, s.ttl[want.Locks.At(r.Key).Start])
		return answer, 0, err
	}
	if len(resp.Values) != 1 || len(resp.NotFounds) != 1 || resp.NotFounds[0] != (len(resp.Values[0]) == 0) {
		return "", 0, fmt.Errorf("lock: %v", resp)
	}
	// The response does not have the time of the commit, so look for the value.
	commit := 0
	for x := range want.Records.At(r.Key).All() {
		if !x.RolledBack && value(x.Start) == string(resp.Values[0]) {
			commit = x.Time
		}
	}
	return read(resp.Values[0], commit, want.Records.At(r.Key))
}

func (s *store) Prewrite(r Prewrite, _ string) (Answer, error) {
	want := s.next()
	if r.ForUpdate == 0 {
		s.ttl[r.Start] = prewriteTTL
	}
	resp, err := s.prewrite(r.Key, r.Primary, uint64(r.Start), uint64(r.ForUpdate))
	if err != nil {
		return "", err
	}
	if len(resp.Errors) > 0 {
		ttl := s.ttl[want.Locks.At(r.Key).Start]
		if r.ForUpdate > 0 {
			// The server says so that the lock has to go.
			ttl = 0
		}
		return s.refusal(resp.Errors[0], r.Key, r.Start, max(r.Start, r.ForUpdate), ttl)
	}
	return Done, nil
}

func (s *store) Commit(r Commit, _ string) (Answer, error) {
	s.next()
	resp, err := s.commit(r.Key, r.Start, r.Time)
	if err != nil {
		return "", err
	}
	if resp.Error != nil {
		return s.refusal(resp.Error, r.Key, r.Start, r.Time, 0)
	}
	return Done, nil
}

func (s *store) Check(r Check, expired bool) (Answer, int, error) {
	s.next()
	now := uint64(r.Caller)
	if expired {
		now = muchLater
	}
	resp, err := send[*kvrpcpb.CheckTxnStatusResponse](s, r.Key, tikvrpc.CmdCheckTxnStatus, &kvrpcpb.CheckTxnStatusRequest{
		PrimaryKey: []byte(r.Key), LockTs: uint64(r.Start), CallerStartTs: uint64(r.Caller), CurrentTs: now, RollbackIfNotExist: true, ResolvingPessimisticLock: r.Pessimistic,
	})
	if err != nil {
		return "", 0, err
	}
	if resp.Error != nil {
		return "", 0, fmt.Errorf("check: %v", resp.Error)
	}
	type status struct {
		ttl, commit uint64
		action      kvrpcpb.Action
	}
	got := status{resp.LockTtl, resp.CommitVersion, resp.Action}
	if got.commit > 0 && got == (status{commit: got.commit}) {
		return Committed, int(got.commit), nil
	}
	answers := map[status]Answer{
		{ttl: s.ttl[r.Start], action: kvrpcpb.Action_MinCommitTSPushed}: Alive,
		{action: kvrpcpb.Action_TTLExpireRollback}:                      Expired,
		{action: kvrpcpb.Action_TTLExpirePessimisticRollback}:           ExpiredPessimistic,
		{action: kvrpcpb.Action_NoAction}:                               WasRolledBack,
		{action: kvrpcpb.Action_LockNotExistRollback}:                   NowRolledBack,
		{action: kvrpcpb.Action_LockNotExistDoNothing}:                  NothingToDo,
	}
	if a, ok := answers[got]; ok {
		return a, 0, nil
	}
	return "", 0, fmt.Errorf("check: unknown answer %+v", got)
}

func (s *store) Resolve(r Resolve, key string) error {
	s.next()
	resp, err := send[*kvrpcpb.ResolveLockResponse](s, key, tikvrpc.CmdResolveLock, &kvrpcpb.ResolveLockRequest{StartVersion: uint64(r.Start), CommitVersion: uint64(r.Commit)})
	if err != nil || resp.Error != nil {
		return fmt.Errorf("resolve: %v, %w", resp, err)
	}
	return nil
}

// ----- The comparison -----

// Same looks at each key.
func (s *store) Same(want *TiKV) error {
	for key := range want.Setting.Keys.All() {
		resp, err := send[*kvrpcpb.MvccGetByKeyResponse](s, key, tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: []byte(key)})
		if err != nil || resp.Error != "" || resp.Info == nil {
			return fmt.Errorf("key %s: %v, %w", key, resp, err)
		}
		if err := sameRecords(resp.Info, newestFirst(want.Records.At(key))); err != nil {
			return fmt.Errorf("key %s: %w", key, err)
		}
		got, l := resp.Info.Lock, want.Locks.At(key)
		if locked := want.Locks.Has(key); !locked || got == nil {
			if locked || got != nil {
				return fmt.Errorf("key %s: lock %v, want %+v", key, got, l)
			}
			continue
		}
		// Only the answer Deadlock shows WaitsFor.
		if err := s.compareLock(key, got, l, s.now == len(s.steps)-1 || want.WaitsFor.Len() == 0); err != nil {
			return fmt.Errorf("key %s: %w", key, err)
		}
	}
	return nil
}

func sameRecords(got *kvrpcpb.MvccInfo, want []Record) error {
	same := len(got.Writes) == len(want) && len(got.Values) == len(want)
	for i := 0; same && i < len(want); i++ {
		w, v, text := got.Writes[i], got.Values[i], ""
		if !want[i].RolledBack {
			text = value(want[i].Start)
		}
		same = w.Type == writeOp(want[i]) && w.StartTs == uint64(want[i].Start) && w.CommitTs == uint64(want[i].Time) && string(w.ShortValue) == text && v.StartTs == w.StartTs && string(v.Value) == text
	}
	if !same {
		return fmt.Errorf("records %v, want %+v", got.Writes, want)
	}
	return nil
}

func (s *store) compareLock(key string, got *kvrpcpb.MvccLock, want Lock, askLimit bool) error {
	text := ""
	if want.Prewritten {
		text = value(want.Start)
	}
	if got.Type != lockOp(want) || got.StartTs != uint64(want.Start) || string(got.Primary) != want.Primary || string(got.ShortValue) != text {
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
	if err != nil || resp.Error == nil || resp.Error.CommitTsExpired == nil || resp.Error.CommitTsExpired.MinCommitTs != uint64(want.MinCommit) {
		return fmt.Errorf("a commit at time 0: %v, %w, want %+v", resp, err, want)
	}
	return nil
}

func TestTiKV(t *testing.T) {
	log.ReplaceGlobals(zap.NewNop(), &log.ZapProperties{})
	// This makes every call in every state of the first one. The second one is too large for that, so its runs are random. But only there, deadlocks happen.
	for _, setting := range []string{"test4", "mixed"} {
		t.Run(setting, func(t *testing.T) {
			modeltest.Runs(t, ".", setting, func(t *testing.T, steps []modeltest.Step[*TiKV]) {
				modeltest.Replay(t, steps, newStore(t, steps))
			})
		})
	}
}
