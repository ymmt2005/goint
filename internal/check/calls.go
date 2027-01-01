package check

import (
	"hash/maphash"
	"slices"
	"sync"

	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// calls gives numbers to the different calls of the steps of a graph. Several workers use it, so the numbers depend on chance until sortCalls has sorted them.
type calls struct {
	mu  sync.Mutex
	all callTable
}

// callTable has calls by their hashes.
type callTable struct {
	list   []exec.Call
	byHash map[uint64][]numbered
}

type numbered struct {
	call   exec.Call
	number uint32
}

// ownCalls are those that one worker knows. Most steps have a call that was there before, and then no worker waits for another one.
type ownCalls struct {
	of    *calls
	known callTable
}

func (c *calls) call(n uint32) exec.Call {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.all.list[n]
}

func (c *calls) share() *ownCalls { return &ownCalls{of: c} }

func (o *ownCalls) number(c exec.Call) uint32 {
	h := hashCall(c)
	n, ok := o.known.find(h, c)
	if !ok {
		o.of.mu.Lock()
		if n, ok = o.of.all.find(h, c); !ok {
			n = uint32(len(o.of.all.list))
			o.of.all.list = append(o.of.all.list, c)
			o.of.all.add(h, c, n)
		}
		o.of.mu.Unlock()
		o.known.add(h, c, n)
	}
	return n
}

func (t *callTable) find(h uint64, c exec.Call) (uint32, bool) {
	for _, n := range t.byHash[h] {
		if n.call.Compare(c) == 0 {
			return n.number, true
		}
	}
	return 0, false
}

func (t *callTable) add(h uint64, c exec.Call, n uint32) {
	if t.byHash == nil {
		t.byHash = map[uint64][]numbered{}
	}
	t.byHash[h] = append(t.byHash[h], numbered{c, n})
}

var callSeed = maphash.MakeSeed()

func hashCall(c exec.Call) uint64 {
	h := maphash.String(callSeed, c.Action)
	what := ""
	defer func() {
		switch e := recover().(type) {
		case nil:
		case *value.Error:
			// It is a set that is too large to list. Nothing in the spec is wrong, so there is no place for this.
			value.Fail(e.Code, "goint cannot write %s of the action %s: %s", what, c.Action, e.Message)
		default:
			panic(e)
		}
	}()
	for _, a := range c.Data {
		what = "the value " + a.Name
		h = value.Mix(value.Mix(h, maphash.String(callSeed, a.Name)), a.Value.Hash())
	}
	for _, r := range c.Refused {
		h = value.Mix(h, maphash.String(callSeed, r))
	}
	if c.Answer != nil {
		what = "the answer"
		h = value.Mix(h, c.Answer.Hash())
	}
	return h
}

// sortCalls gives the calls numbers that depend only on the spec.
func (s *search) sortCalls(g *Graph, known *calls) {
	old := make([]uint32, len(known.all.list))
	for i := range old {
		old[i] = uint32(i)
	}
	slices.SortFunc(old, func(a, b uint32) int { return known.all.list[a].Compare(known.all.list[b]) })
	number := make([]uint32, len(old))
	for i, o := range old {
		number[o] = uint32(i)
		g.Calls = append(g.Calls, known.all.list[o])
	}
	s.chunks(g.Len(), func(*worker) func(chunk, from, to int) {
		return func(c, from, to int) {
			for i, n := range g.calls[c] {
				g.calls[c][i] = number[n]
			}
			for state := from; state < to; state++ {
				next, calls := g.Steps(uint32(state))
				for i := 0; i < len(next); {
					end := i + 1
					for end < len(next) && next[end] == next[i] {
						end++
					}
					slices.Sort(calls[i:end])
					i = end
				}
			}
		}
	})
}
