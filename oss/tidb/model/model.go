// Package model is the transactions of TiKV, with one action for each call of its storage engine, as ../tikv.qnt. It is a port for an experiment with models in Go, see docs/gointml.md.
//
// A client gets a time when its transaction starts, and another one for its commit. An optimistic client reads its keys, and then writes. A pessimistic one locks what it writes first.
// It writes in two phases: a prewrite puts a lock with the new value on each key, and the commit of one of them, the primary key, decides. Whoever meets a lock asks at the primary key of that transaction what became of it, and ends it on the other keys.
//
// Derived from DistributedTransaction/DistributedTransaction.tla of https://github.com/pingcap/tla-plus (by PingCAP, Apache License 2.0). It is changed:
//   - It is written in Go. The keys that a client waits for are one set, since it never waits for two kinds of answers. The data and the responses are left out: they were only there for the invariants.
//   - The server does what the storage engine of the mock of TiKV in https://github.com/tikv/client-go does. "In the source" marks the places where the model of PingCAP does something else.
//   - A transaction hears of a deadlock, as with the engine. The source has no deadlocks.
//   - Two slips are repaired: there, only a client that waits for pessimistic locks looks after the locks of others, and a client never tries again to commit, since a stage is misspelled.
package model

import "github.com/ymmt2005/goint/spec"

// Setting says who does what.
type Setting struct {
	Keys  spec.Set[string]
	Roles spec.Map[string, Role]
	// Remember: the clients remember what they have read. No step looks at it, only SnapshotIsolation, so it is false in the settings for tests.
	Remember bool
}

// Role is what a client does. A pessimistic one reads a key when it locks it, so its Reads are empty.
type Role struct {
	Pessimistic   bool
	Reads, Writes spec.Set[string]
	Primary       string
}

// Settings has Test1, Test3 and Test4 of the source. In "mixed", the optimistic client reads one key and writes the other.
var Settings = map[string]Setting{
	"test1": {Keys: spec.SetOf("k1", "k2"), Roles: spec.MapOf(map[string]Role{
		"c1": {Pessimistic: true, Primary: "k1", Writes: spec.SetOf("k1", "k2")},
		"c2": {Pessimistic: true, Primary: "k1", Writes: spec.SetOf("k1")},
		"c3": {Primary: "k2", Reads: spec.SetOf("k1", "k2"), Writes: spec.SetOf("k1", "k2")},
	})},
	"test4": {Keys: spec.SetOf("k1"), Roles: spec.MapOf(map[string]Role{
		"c1": {Pessimistic: true, Primary: "k1", Writes: spec.SetOf("k1")},
		"c2": {Primary: "k1", Reads: spec.SetOf("k1"), Writes: spec.SetOf("k1")},
	})},
	"mixed": {Keys: spec.SetOf("k1", "k2"), Roles: spec.MapOf(map[string]Role{
		"c1": {Pessimistic: true, Primary: "k1", Writes: spec.SetOf("k1", "k2")},
		"c2": {Pessimistic: true, Primary: "k1", Writes: spec.SetOf("k1")},
		"c3": {Primary: "k2", Reads: spec.SetOf("k1"), Writes: spec.SetOf("k2")},
	})},
	// This one is Test3, for the invariants: it checks what the clients have read.
	"remember": {Remember: true, Keys: spec.SetOf("k1", "k2"), Roles: spec.MapOf(map[string]Role{
		"c1": {Pessimistic: true, Primary: "k1", Writes: spec.SetOf("k1", "k2")},
		"c2": {Primary: "k1", Reads: spec.SetOf("k1", "k2"), Writes: spec.SetOf("k1", "k2")},
	})},
}

// Stage is how far a client is.
type Stage string

const (
	Idle       Stage = ""
	Reading    Stage = "reading"
	Locking    Stage = "locking"
	Prewriting Stage = "prewriting"
	Committing Stage = "committing"
)

// Client is what a client knows. All times are 0 if there is none.
type Client struct {
	Stage Stage
	// Start is when the transaction has begun, which is also its name. ForUpdate is the time of its pessimistic locks, and Commit that of its commit.
	Start, ForUpdate, Commit int
	// Waits has the keys whose answers are missing. It is empty for a client that commits, since that is its last step.
	Waits spec.Set[string]
	// Seen has the time of the commit that wrote the value that the client has read.
	Seen spec.Map[string, int]
}

// Request is what a client sends. Start is the transaction that it is about.
type Request interface{ isRequest() }

type (
	// Read reads a key, as it was at the start.
	Read struct {
		Start int
		Key   string
	}
	// LockKey takes a pessimistic lock, and reads the key as it was at ForUpdate.
	LockKey struct {
		Start        int
		Primary, Key string
		ForUpdate    int
	}
	// Prewrite is the first phase of writing. ForUpdate is 0 for an optimistic transaction.
	Prewrite struct {
		Start        int
		Primary, Key string
		ForUpdate    int
	}
	// Commit is the second phase, on the primary key.
	Commit struct {
		Start int
		Key   string
		Time  int
	}
	// Check asks at the primary key what became of a transaction. Caller is when the one who asks has started, and Pessimistic whether it has met a pessimistic lock.
	Check struct {
		Start       int
		Key         string
		Caller      int
		Pessimistic bool
	}
	// Resolve ends a transaction on the other keys. Commit is the time of its commit, or 0 if it is rolled back.
	Resolve struct{ Start, Commit int }
)

func (Read) isRequest()     {}
func (LockKey) isRequest()  {}
func (Prewrite) isRequest() {}
func (Commit) isRequest()   {}
func (Check) isRequest()    {}
func (Resolve) isRequest()  {}

// Lock is the lock on a key. Start is that of its transaction, and 0 if there is no lock.
type Lock struct {
	Prewritten bool // or pessimistic
	Start      int
	Primary    string
	ForUpdate  int
	// MinCommit: the transaction cannot commit before this time. It is 0 if there is no such limit. In the source, only a check sets one.
	MinCommit int
}

// Record says how a transaction has ended on a key. Time is that of its commit, or Start if it is rolled back.
type Record struct {
	RolledBack  bool
	Start, Time int
}

// Waiting is a transaction that waits for the lock of another one.
type Waiting struct{ Waiter, Holder int }

// Answer is what the server says. The details are in the state after the step: which lock it was, and what the newest record is.
type Answer string

const (
	Done Answer = "done"
	// Value comes with the time of the commit that wrote the value, or 0 if there is none.
	Value Answer = "value"
	// Locked is the lock of another transaction. For a read, it can also be its own.
	Locked   Answer = "locked"
	Deadlock Answer = "deadlock"
	// Conflict is with the newest record.
	Conflict          Answer = "conflict"
	RolledBack        Answer = "rolled back"
	NoPessimisticLock Answer = "no pessimistic lock"
	// TooEarly is a commit before MinCommit.
	TooEarly Answer = "too early"
	NotFound Answer = "not found"

	// These are the answers to Check. Committed comes with the time of the commit.

	Committed Answer = "committed"
	// Alive: the lock is not old enough.
	Alive Answer = "alive"
	// Expired and ExpiredPessimistic: the lock was old enough, so the server has taken it away.
	Expired            Answer = "expired"
	ExpiredPessimistic Answer = "expired pessimistic"
	// WasRolledBack, NowRolledBack and NothingToDo: there was no lock.
	WasRolledBack Answer = "was rolled back"
	NowRolledBack Answer = "now rolled back"
	NothingToDo   Answer = "nothing to do"
)

// Nobody is there instead of a client if an answer gets lost, or if nobody waits for it.
const Nobody = ""

// TiKV is the server and its clients.
type TiKV struct {
	Setting Setting
	// Now is the time that a client gets next.
	Now     int
	Clients spec.Map[string, Client]
	// Requests are all that were ever sent.
	Requests spec.Set[Request]
	Locks    spec.Map[string, Lock]
	Records  spec.Map[string, spec.Set[Record]]
	// WaitsFor: the engine remembers who has waited for whom, to find deadlocks.
	WaitsFor spec.Set[Waiting]
}

func (t *TiKV) Init(setting Setting) {
	t.Setting, t.Now = setting, 1
	for c := range setting.Roles.Keys().All() {
		t.Clients.Set(c, Client{})
	}
	for k := range setting.Keys.All() {
		t.Records.Set(k, spec.SetOf[Record]())
	}
}

func (t *TiKV) Step() {
	spec.Any(
		func() {
			// A client that never goes on has crashed.
			c := spec.OneOf(t.Clients.Keys())
			spec.Require(t.Clients.At(c).Stage != Committing && t.Clients.At(c).Waits.Len() == 0)
			switch t.Clients.At(c).Stage {
			case Idle:
				t.Begin(c)
			case Reading, Locking:
				t.SendPrewrites(c)
			case Prewriting:
				t.SendCommit(c)
			}
		},
		func() {
			// The server can get a request at any time, also twice, or never.
			r := spec.OneOf(t.Requests)
			switch r := r.(type) {
			case Read:
				heardBy := spec.OneOf(t.waiting(Reading, r.Start, r.Key))
				t.Read(r, heardBy)
			case LockKey:
				spec.Require(!t.locksAfterPrewrite(r))
				heardBy := spec.OneOf(t.waiting(Locking, r.Start, r.Key))
				t.Lock(r, heardBy)
			case Prewrite:
				spec.Require(!t.prewritesAfterConflict(r))
				heardBy := spec.OneOf(t.waiting(Prewriting, r.Start, r.Key))
				t.Prewrite(r, heardBy)
			case Commit:
				heardBy := spec.OneOf(t.waiting(Committing, r.Start, r.Key))
				t.Commit(r, heardBy)
			case Check:
				// The request does not say whether the lock is old enough to be taken away.
				expired := spec.OneOf(spec.SetOf(false, true))
				spec.Require(expired || t.Locks.At(r.Key).Start == r.Start)
				t.Check(r, expired)
			case Resolve:
				key := spec.OneOf(t.Setting.Keys)
				t.Resolve(r, key)
			}
		},
	)
}

// waiting has the client that waits for the answer to a request, and Nobody.
func (t *TiKV) waiting(stage Stage, start int, key string) spec.Set[string] {
	who := spec.Filter(t.Clients.Keys(), func(name string) bool {
		c := t.Clients.At(name)
		return c.Stage == stage && c.Start == start && (stage == Committing || c.Waits.Has(key))
	})
	who.Add(Nobody)
	return who
}

// ----- Two calls that the model leaves out, since the engine's answer looks like a mistake -----

// locksAfterPrewrite is a lock request that comes once more after the prewrite of the key. The engine turns the lock back into a pessimistic one, and a commit then deletes the key.
// In the source, the lock stays as it is. TiKV refuses the request.
func (t *TiKV) locksAfterPrewrite(r LockKey) bool {
	l, rs := t.Locks.At(r.Key), t.Records.At(r.Key)
	return l.Start == r.Start && l.Prewritten && newest(rs) <= r.ForUpdate && !isRolledBack(rs, r.Start)
}

// prewritesAfterConflict is the prewrite of a key with a pessimistic lock and a record that is newer than the transaction. The engine finds a conflict, although the lock was given for a later time.
// In the source and in TiKV, it succeeds. So with the engine, a pessimistic client that had to lock again can never commit.
func (t *TiKV) prewritesAfterConflict(r Prewrite) bool {
	l := t.Locks.At(r.Key)
	return l.Start == r.Start && !l.Prewritten && newest(t.Records.At(r.Key)) > r.Start
}

// ----- The clients -----

// Begin starts a transaction.
func (t *TiKV) Begin(c string) {
	role := t.Setting.Roles.At(c)
	client := Client{Stage: Reading, Start: t.Now, Waits: role.Reads}
	if role.Pessimistic {
		client = Client{Stage: Locking, Start: t.Now, ForUpdate: t.Now, Waits: role.Writes}
	}
	for k := range client.Waits.All() {
		if role.Pessimistic {
			t.Requests.Add(LockKey{t.Now, role.Primary, k, t.Now})
		} else {
			t.Requests.Add(Read{t.Now, k})
		}
	}
	t.Clients.Set(c, client)
	t.Now++
}

// SendPrewrites is the first phase of writing.
func (t *TiKV) SendPrewrites(c string) {
	role, client := t.Setting.Roles.At(c), t.Clients.At(c)
	client.Stage, client.Waits = Prewriting, role.Writes
	t.Clients.Set(c, client)
	for k := range role.Writes.All() {
		t.Requests.Add(Prewrite{client.Start, role.Primary, k, client.ForUpdate})
	}
}

// SendCommit is the second phase. The client only commits the primary key. Whoever meets a lock on another one does the rest.
func (t *TiKV) SendCommit(c string) {
	primary, client := t.Setting.Roles.At(c).Primary, t.Clients.At(c)
	client.Stage, client.Commit = Committing, t.Now
	t.Clients.Set(c, client)
	t.Requests.Add(Commit{client.Start, primary, t.Now})
	t.Now++
}

// hear is a client that has an answer for a key. value is the time of the commit that wrote what it has read.
func (t *TiKV) hear(heardBy, key string, value int, hasValue bool) {
	if heardBy == Nobody {
		return
	}
	c := t.Clients.At(heardBy)
	c.Waits.Remove(key)
	if hasValue && t.Setting.Remember {
		c.Seen.Set(key, value)
	}
	t.Clients.Set(heardBy, c)
}

// meetLock is a client that hears of the lock of a transaction. It asks at the primary key what became of it.
func (t *TiKV) meetLock(heardBy string, l Lock, caller int) {
	if heardBy != Nobody {
		t.Requests.Add(Check{l.Start, l.Primary, caller, !l.Prewritten})
	}
}

// ----- The server: what it does with each request, and what the client does with the answer -----

// Read reads a key. With Value, it also returns the time of the commit that wrote it. A pessimistic lock does not stop readers, since its transaction gets the time of its commit later.
// In the source, a lock that is younger than the reader stops it, and one of its own does not.
func (t *TiKV) Read(r Read, heardBy string) (Answer, int) {
	l := t.Locks.At(r.Key)
	if l.Prewritten && l.Start <= r.Start {
		t.meetLock(heardBy, l, r.Start)
		return Locked, 0
	}
	value := readable(t.Records.At(r.Key), r.Start)
	t.hear(heardBy, r.Key, value, true)
	return Value, value
}

// Lock gives a pessimistic lock, and reads the key as Read does.
// In the source, a transaction that has the lock already always gets it again, one that is rolled back hears that before a conflict, and one that has committed the key gets no answer.
func (t *TiKV) Lock(r LockKey, heardBy string) (Answer, int) {
	l, rs, client := t.Locks.At(r.Key), t.Records.At(r.Key), t.Clients.At(heardBy)
	if l.Start != 0 && l.Start != r.Start {
		if waitsForOther(t.WaitsFor, l.Start, r.Start, t.Clients.Keys().Len()) {
			return Deadlock, 0
		}
		t.WaitsFor.Add(Waiting{r.Start, l.Start})
		// A client that wants a pessimistic lock does not say when it has started.
		t.meetLock(heardBy, l, 0)
		return Locked, 0
	}
	if newest(rs) > r.ForUpdate {
		if heardBy != Nobody && newest(rs) > client.ForUpdate {
			// It tries again with a new time. If it has done so already, this answer is an old one.
			client.ForUpdate = t.Now
			t.Clients.Set(heardBy, client)
			r.ForUpdate = t.Now
			t.Requests.Add(r)
			t.Now++
		}
		return Conflict, 0
	}
	if isRolledBack(rs, r.Start) {
		return RolledBack, 0
	}
	if !l.Prewritten && l.ForUpdate < r.ForUpdate {
		t.Locks.Set(r.Key, Lock{Start: r.Start, Primary: r.Primary, ForUpdate: r.ForUpdate, MinCommit: r.ForUpdate + 1})
	}
	value := readable(rs, r.ForUpdate)
	// If the client has tried again with a new time, this answer is an old one.
	if client.ForUpdate == r.ForUpdate {
		t.hear(heardBy, r.Key, value, true)
	}
	return Value, value
}

// Prewrite puts a lock with the new value on a key. A repeated one succeeds again. In the source, that of a pessimistic transaction is refused.
func (t *TiKV) Prewrite(r Prewrite, heardBy string) Answer {
	l, rs, pessimistic := t.Locks.At(r.Key), t.Records.At(r.Key), r.ForUpdate > 0
	if l.Start != 0 && l.Start != r.Start {
		// A pessimistic transaction that has lost a lock is at its end.
		if !pessimistic {
			t.meetLock(heardBy, l, r.Start)
		}
		return Locked
	}
	if l.Start == 0 {
		switch {
		case pessimistic:
			// In the source, it can also prewrite without its lock if nothing is newer, since TiKV has a mode that can lose locks. The engine has not.
			return NoPessimisticLock
		case newest(rs) > r.Start:
			// After its commit, an optimistic one meets its own record here. In the source, nothing happens then.
			return Conflict
		case isRolledBack(rs, r.Start):
			return RolledBack
		}
	}
	if !l.Prewritten {
		// Only the primary key has the limit, since a check only looks there.
		limit := 0
		if r.Key == r.Primary {
			limit = max(l.MinCommit, r.Start+1, r.ForUpdate+1)
		}
		t.Locks.Set(r.Key, Lock{Prewritten: true, Start: r.Start, Primary: r.Primary, MinCommit: limit})
	}
	t.hear(heardBy, r.Key, 0, false)
	return Done
}

// Commit commits a key.
func (t *TiKV) Commit(r Commit, heardBy string) Answer {
	// The engine forgets for whom this transaction waited, also if it refuses.
	t.WaitsFor = spec.Filter(t.WaitsFor, func(w Waiting) bool { return w.Waiter != r.Start })
	l := t.Locks.At(r.Key)
	if l.Start != r.Start || !l.Prewritten {
		if commitOf(t.Records.At(r.Key), r.Start) > 0 {
			return Done
		}
		return NotFound
	}
	if r.Time < l.MinCommit {
		client := t.Clients.At(heardBy)
		if heardBy != Nobody && client.Commit < l.MinCommit {
			// It tries again with a new time.
			client.Commit = t.Now
			t.Clients.Set(heardBy, client)
			r.Time = t.Now
			t.Requests.Add(r)
			t.Now++
		}
		return TooEarly
	}
	t.Locks.Delete(r.Key)
	t.write(r.Key, r.Start, r.Time)
	return Done
}

// Check is somebody who asks what became of a transaction. Only if its lock is old enough, the server takes it away. Otherwise, a reader makes it commit later. With Committed, it also returns the time of the commit.
func (t *TiKV) Check(r Check, expired bool) (Answer, int) {
	l, rs := t.Locks.At(r.Key), t.Records.At(r.Key)
	commit, rolledBack := commitOf(rs, r.Start), isRolledBack(rs, r.Start)
	if l.Start == r.Start {
		switch {
		case !expired:
			if l.MinCommit > 0 {
				l.MinCommit = max(l.MinCommit, r.Caller+1)
				t.Locks.Set(r.Key, l)
			}
			return Alive, 0
		case !l.Prewritten && r.Pessimistic:
			t.Locks.Delete(r.Key)
			return ExpiredPessimistic, 0
		}
		t.Locks.Delete(r.Key)
		t.write(r.Key, r.Start, 0)
		t.Requests.Add(Resolve{r.Start, 0})
		return Expired, 0
	}
	if commit > 0 {
		t.Requests.Add(Resolve{r.Start, commit})
		return Committed, commit
	}
	if !r.Pessimistic {
		// Without a lock, the source takes the transaction as expired.
		t.write(r.Key, r.Start, 0)
		t.Requests.Add(Resolve{r.Start, 0})
	}
	switch {
	case rolledBack:
		return WasRolledBack, 0
	case r.Pessimistic:
		return NothingToDo, 0
	}
	return NowRolledBack, 0
}

// Resolve ends a transaction on a key. Each key is in a region of its own, so this is a request for each. If the transaction has no lock there, nothing happens.
func (t *TiKV) Resolve(r Resolve, key string) {
	if t.Locks.At(key).Start == r.Start {
		t.Locks.Delete(key)
		t.write(key, r.Start, r.Commit)
	}
}

// write writes down how a transaction has ended on a key. commit is 0 if it is rolled back.
// The engine keeps all rollbacks. In the source, a new one replaces older ones, except for those on the primary key of a pessimistic transaction that still had its lock there.
func (t *TiKV) write(key string, start, commit int) {
	rs := t.Records.At(key)
	if commit > 0 {
		rs.Add(Record{Start: start, Time: commit})
	} else {
		rs.Add(Record{RolledBack: true, Start: start, Time: start})
	}
	t.Records.Set(key, rs)
}

// ----- Questions about records -----

func highest(times spec.Set[int]) int {
	top := 0
	for t := range times.All() {
		top = max(top, t)
	}
	return top
}

// newest is the time of the newest record. A rollback counts, too, also that of another transaction. In the source, only commits count for a pessimistic lock.
func newest(rs spec.Set[Record]) int {
	return highest(spec.Apply(rs, func(r Record) int { return r.Time }))
}

// readable is the time of the commit that a reader at a time can see.
func readable(rs spec.Set[Record], time int) int {
	return newest(spec.Filter(rs, func(r Record) bool { return !r.RolledBack && r.Time <= time }))
}

// commitOf is the time of the commit of a transaction, or 0.
func commitOf(rs spec.Set[Record], start int) int {
	return newest(spec.Filter(rs, func(r Record) bool { return !r.RolledBack && r.Start == start }))
}

func isRolledBack(rs spec.Set[Record], start int) bool {
	return rs.Has(Record{RolledBack: true, Start: start, Time: start})
}

// waitsForOther says whether a transaction waits for another one, maybe through others. There are at most n transactions.
func waitsForOther(all spec.Set[Waiting], from, other, n int) bool {
	reached := spec.SetOf(from)
	for range n {
		for w := range all.All() {
			if reached.Has(w.Waiter) {
				reached.Add(w.Holder)
			}
		}
	}
	return from != other && reached.Has(other)
}

// ----- The invariants of the source. Those about responses are now about the records that lead to them -----

func (t *TiKV) isCommitted(key string, start int) bool { return commitOf(t.Records.At(key), start) > 0 }

// CommitOrAbort: somebody who commits hears that it is done or that it failed, and never both. Once the lock is gone, there is a record, and only one.
func (t *TiKV) CommitOrAbort() bool {
	return spec.ForAll(t.Requests, func(r Request) bool {
		switch r := r.(type) {
		case Commit:
			return t.Locks.At(r.Key).Start == r.Start || t.isCommitted(r.Key, r.Start) || isRolledBack(t.Records.At(r.Key), r.Start)
		default:
			return true
		}
	})
}

// CommitConsistency: if the primary key is committed, each other key is committed or still has its lock. Otherwise, no key is committed.
func (t *TiKV) CommitConsistency() bool {
	return spec.ForAll(t.Clients.Keys(), func(c string) bool {
		role, start := t.Setting.Roles.At(c), t.Clients.At(c).Start
		if start == 0 || !t.isCommitted(role.Primary, start) {
			return !spec.Exists(t.Setting.Keys, func(k string) bool { return t.isCommitted(k, start) })
		}
		return spec.ForAll(role.Writes, func(k string) bool { return (t.Locks.At(k).Start == start) != t.isCommitted(k, start) })
	})
}

// forAllRecords asks about the records of each key.
func (t *TiKV) forAllRecords(f func(key string, r Record) bool) bool {
	return spec.ForAll(t.Setting.Keys, func(k string) bool {
		return spec.ForAll(t.Records.At(k), func(r Record) bool { return f(k, r) })
	})
}

// WriteConsistency: a commit is after the start.
func (t *TiKV) WriteConsistency() bool {
	return t.forAllRecords(func(_ string, r Record) bool {
		return r.RolledBack && r.Time == r.Start || !r.RolledBack && r.Time > r.Start
	})
}

// UniqueLockOrWrite: no transaction has a lock on a key and also a record.
func (t *TiKV) UniqueLockOrWrite() bool {
	return t.forAllRecords(func(k string, r Record) bool { return r.Start != t.Locks.At(k).Start })
}

// UniqueWrite: no transaction has two records on a key.
func (t *TiKV) UniqueWrite() bool {
	return t.forAllRecords(func(k string, a Record) bool {
		return spec.ForAll(t.Records.At(k), func(b Record) bool { return a.Start != b.Start || a == b })
	})
}

// TimesConsistency: no time in a request is from the future.
func (t *TiKV) TimesConsistency() bool {
	return spec.ForAll(t.Requests, func(r Request) bool {
		switch r := r.(type) {
		case Read:
			return r.Start < t.Now
		case LockKey:
			return max(r.Start, r.ForUpdate) < t.Now
		case Prewrite:
			return max(r.Start, r.ForUpdate) < t.Now
		case Commit:
			return max(r.Start, r.Time) < t.Now
		case Check:
			return max(r.Start, r.Caller) < t.Now
		case Resolve:
			return max(r.Start, r.Commit) < t.Now
		default:
			return false
		}
	})
}

// CommitsPrewritten: no commit meets a pessimistic lock. The engine does not look whether it does, which would delete the key. It never has to, since the model leaves out the lock request after a prewrite.
func (t *TiKV) CommitsPrewritten() bool {
	ready := func(start int) bool {
		return spec.ForAll(t.Locks.Keys(), func(k string) bool { return t.Locks.At(k).Start != start || t.Locks.At(k).Prewritten })
	}
	return spec.ForAll(t.Requests, func(r Request) bool {
		switch r := r.(type) {
		case Commit:
			return ready(r.Start)
		case Resolve:
			return r.Commit == 0 || ready(r.Start)
		default:
			return true
		}
	})
}

// SnapshotIsolation: what an optimistic client has read is what its snapshot has now, and what a pessimistic one has read is the newest value before its commit. Without Remember, it says nothing.
func (t *TiKV) SnapshotIsolation() bool {
	return spec.ForAll(t.Clients.Keys(), func(name string) bool {
		role, c := t.Setting.Roles.At(name), t.Clients.At(name)
		return spec.ForAll(c.Seen.Keys(), func(k string) bool {
			if role.Pessimistic {
				return !t.isCommitted(role.Primary, c.Start) || c.Seen.At(k) == readable(t.Records.At(k), c.ForUpdate)
			}
			return c.Seen.At(k) == readable(t.Records.At(k), c.Start)
		})
	})
}

// NoLostUpdate is not in the source: nobody writes over a commit that came after the snapshot of an optimistic client, or after the last lock of a pessimistic one.
func (t *TiKV) NoLostUpdate() bool {
	return spec.ForAll(t.Clients.Keys(), func(name string) bool {
		c := t.Clients.At(name)
		return spec.ForAll(t.Setting.Roles.At(name).Writes, func(k string) bool {
			rs := t.Records.At(k)
			commit := commitOf(rs, c.Start)
			return commit == 0 || readable(rs, commit-1) <= max(c.Start, c.ForUpdate)
		})
	})
}
