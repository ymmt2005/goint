package check

import (
	"runtime"
	"runtime/debug"
	"runtime/metrics"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

const counting = `module main { var n: int
  action init = n' = 0
  action step = all { n < 9, n' = n + 1 }
  action never = all { n > 9, n' = n }
  action stay = n' = n
  val small = n < 3
  val two = n == 2
  val three = n == 3
  val ten = n == 10 }`

// TestLimitLosesNothing checks that a search that stops at MaxStates also looks at the states that it has found last.
func TestLimitLosesNothing(t *testing.T) {
	const src = `module main { var n: int
  var m: int
  action init = all { n' = 0, m' = 0 }
  action step = { nondet i = 1.to(1000).oneOf() all { n' = n + 1, m' = i } }
  action many = { nondet i = 1.to(1000).oneOf() all { n' = 1, m' = i } }
  val low = n < 2
  val zero = n < 1
  val two = n == 2
  val fine = 1 / (2 - n) > -1 }`
	for _, workers := range []int{1, 4} {
		// The first step leads to 1000 states, and the second one to 1000 others.
		p := actions(t, src, "init", "step", "low", "two", "fine")
		o := Options{Invariants: []int{2}, Observations: []int{3}, MaxStates: 1500, Workers: workers}
		r, err := Run(t.Context(), p, o)
		if err != nil {
			t.Fatal(err)
		}
		if tr := r.Violated[2]; tr == nil || len(tr.States) != 3 || len(tr.Steps) != 3 || r.Reached[3] == nil {
			t.Errorf("%+v", r)
		}
		if r.Complete || r.Depth != 2 || r.States <= 1500 || r.States > 2001 {
			t.Errorf("%d states, depth %d, complete %v", r.States, r.Depth, r.Complete)
		}
		o.Invariants = []int{4}
		if _, err := Run(t.Context(), p, o); err == nil || !strings.Contains(err.Error(), "Division by zero") {
			t.Errorf("got %v", err)
		}

		p = actions(t, src, "many", "step", "zero")
		r, err = Run(t.Context(), p, Options{Invariants: []int{2}, MaxStates: 500, Workers: workers})
		if err != nil || r.Violated[2] == nil || r.Depth != 0 {
			t.Errorf("too many initial states: %+v, %v", r, err)
		}
	}
}

// TestMaxHeap checks that a search that stops at MaxHeap also looks at what it has found.
func TestMaxHeap(t *testing.T) {
	const src = `module main { var n: int
  action init = any { n' = 7, n' = 0 }
  action step = n' = n + 1
  val small = n < 5
  val nat = n >= 0 }`
	runtime.GC()
	p := actions(t, src, "init", "step", "small", "nat")
	// The heap has more than one byte, so the first state ends the search.
	o := Options{Invariants: []int{2}, MaxHeap: 1}
	r, err := Run(t.Context(), p, o)
	if err != nil || r.Violated[2] == nil || r.Complete || r.Limit != HeapLimit || r.States != 1 {
		t.Errorf("got %+v, %v", r, err)
	}
	o.Invariants = []int{3}
	r, err = Run(t.Context(), p, o)
	if err != nil || len(r.Violated) > 0 || r.Complete || r.Limit != HeapLimit || r.States != 1 {
		t.Errorf("got %+v, %v", r, err)
	}
	o.MaxHeap, o.MaxStates = 1<<40, 100
	r, err = Run(t.Context(), p, o)
	if err != nil || r.Complete || r.Limit != StatesLimit {
		t.Errorf("got %+v, %v", r, err)
	}
	// If there are no new states, the search is complete with any heap.
	o = Options{MaxHeap: 1 << 40}
	r, err = Run(t.Context(), actions(t, src, "init", "init"), o)
	if err != nil || !r.Complete || r.Limit != NoLimit || r.States != 2 {
		t.Errorf("got %+v, %v", r, err)
	}
}

// TestOptions checks what ends a search, and whether it says that a step was possible.
func TestOptions(t *testing.T) {
	for _, c := range []struct {
		name, step            string
		set                   func(o *Options, small, two, three, ten int)
		states, depth         int
		complete, stepped     bool
		progress              []int
		violated, reachedSize int
	}{
		{"no limit", "step", func(o *Options, _, _, _, _ int) {}, 10, 9, true, true, []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0, 0},
		{"steps", "step", func(o *Options, _, _, _, _ int) { o.MaxSteps = 2 }, 3, 2, false, true, []int{1, 2, 3}, 0, 0},
		{"a violation at the limit", "step", func(o *Options, small, _, _, _ int) { o.MaxSteps, o.Invariants = 3, []int{small} },
			4, 3, false, true, []int{1, 2, 3}, 1, 0},
		{"a violation after the limit", "step", func(o *Options, small, _, _, _ int) { o.MaxSteps, o.Invariants = 2, []int{small} },
			3, 2, false, true, []int{1, 2, 3}, 0, 0},
		{"the first of two observations", "step", func(o *Options, _, two, three, _ int) {
			o.StopWhenReached, o.Observations = true, []int{three, two}
		}, 3, 2, false, true, []int{1, 2}, 0, 1},
		{"an observation without stopping", "step", func(o *Options, _, two, _, ten int) { o.Observations = []int{two, ten} },
			10, 9, true, true, []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0, 1},
		{"stopping without anything reached", "step", func(o *Options, _, _, _, ten int) {
			o.StopWhenReached, o.Observations = true, []int{ten}
		}, 10, 9, true, true, []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0, 0},
		{"a violation and an observation in one state", "step", func(o *Options, small, _, three, _ int) {
			o.StopWhenReached, o.Observations, o.Invariants = true, []int{three}, []int{small}
		}, 4, 3, false, true, []int{1, 2, 3}, 1, 1},
		{"no step", "never", func(o *Options, _, _, _, _ int) {}, 1, 0, true, false, []int{1}, 0, 0},
		{"a step that changes nothing", "stay", func(o *Options, _, _, _, _ int) {}, 1, 0, true, true, []int{1}, 0, 0},
	} {
		t.Run(c.name, func(t *testing.T) {
			p := actions(t, counting, "init", c.step, "small", "two", "three", "ten")
			for _, workers := range []int{1, 4} {
				var progress []int
				o := Options{Workers: workers, Progress: func(states, steps int) {
					if steps != len(progress) {
						t.Errorf("progress after %d steps, want %d", steps, len(progress))
					}
					progress = append(progress, states)
				}}
				c.set(&o, 2, 3, 4, 5)
				r, err := Run(t.Context(), p, o)
				if err != nil {
					t.Fatal(err)
				}
				if r.States != c.states || r.Depth != c.depth || r.Complete != c.complete || r.Stepped != c.stepped ||
					len(r.Violated) != c.violated || len(r.Reached) != c.reachedSize || !slices.Equal(progress, c.progress) {
					t.Errorf("with %d workers: %+v, progress %v", workers, r, progress)
				}
			}
		})
	}
}

// TestWatchHeapEnds checks that nothing of a search is in memory once it is over, also if it ends while goint looks at the heap.
func TestWatchHeapEnds(t *testing.T) {
	type search struct {
		heavy atomic.Bool
		_     [20_000_000]byte
	}
	live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	for i := range 40 {
		var stops []func()
		for range 6 {
			stops = append(stops, WatchHeap(300_000_000, &new(search).heavy))
		}
		// There is garbage, so all of them take the second look.
		garbage := make([]byte, 400_000_000)
		runtime.GC()
		runtime.KeepAlive(garbage)
		time.Sleep(time.Duration(i*300) * time.Microsecond)
		for _, stop := range stops {
			stop()
		}
		stops = nil
		runtime.GC()
		if metrics.Read(live); live[0].Value.Uint64() > 15_000_000 {
			t.Fatalf("%d: %d bytes are left", i, live[0].Value.Uint64())
		}
	}
}

// TestRoomForTwoBlocks checks that a question for a large block knows of the blocks before it, which no collection has seen yet.
func TestRoomForTwoBlocks(t *testing.T) {
	// A large block could start a collection by itself.
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	runtime.GC()
	h := heap{most: 150_000_000}
	if h.tooMuch(100_000_000) {
		t.Fatal("there is no room for the first block")
	}
	first := make([]byte, 100_000_000)
	if !h.tooMuch(100_000_000) {
		t.Error("there is room for the second block")
	}
	runtime.KeepAlive(first)
	// Now the first block is garbage.
	if h.tooMuch(100_000_000) {
		t.Error("there is no room after the first block is gone")
	}
	second := make([]byte, 100_000_000)
	if !h.tooMuch(100_000_000) {
		t.Error("there is room for a block after the second one")
	}
	runtime.KeepAlive(second)
}

// TestRoomAfterCollection has several blocks, also with a collection that ends between the answer and the allocation. This can happen at any time, and also in the allocation itself.
func TestRoomAfterCollection(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	for _, collect := range []bool{false, true} {
		runtime.GC()
		h := heap{most: 250_000_000}
		var blocks [][]byte
		for i := range 2 {
			if h.tooMuch(100_000_000) {
				t.Fatalf("there is no room for block %d", i)
			}
			if collect {
				runtime.GC()
			}
			blocks = append(blocks, make([]byte, 100_000_000))
		}
		if !h.tooMuch(100_000_000) {
			t.Errorf("there is room for the third block, with collections: %t", collect)
		}
		runtime.KeepAlive(blocks)
		if blocks = nil; h.tooMuch(200_000_000) {
			t.Errorf("there is no room after the blocks are gone, with collections: %t", collect)
		}
	}
}

// TestGarbageIsNotHeavy checks that a search does not end because of memory that nobody uses anymore.
func TestGarbageIsNotHeavy(t *testing.T) {
	large := make([]byte, 100_000_000)
	runtime.GC()
	runtime.KeepAlive(large)
	var heavy atomic.Bool
	WatchHeap(50_000_000, &heavy)()
	if heavy.Load() {
		t.Error("garbage is heavy")
	}
	large = make([]byte, 100_000_000)
	WatchHeap(50_000_000, &heavy)()
	if runtime.GC(); !heavy.Load() {
		WatchHeap(50_000_000, &heavy)()
	}
	runtime.KeepAlive(large)
	if !heavy.Load() {
		t.Error("100 MB in use are not heavy")
	}
}
