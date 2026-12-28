package check

import (
	"math/rand/v2"
	"slices"
	"sync"
	"testing"

	"github.com/ymmt2005/goint/internal/value"
)

// TestList reads old elements while others are added.
func TestList(t *testing.T) {
	var l list[value.Value]
	const n = 5 * pageSize
	seen := make(chan uint32, n)
	go func() {
		defer close(seen)
		for i := range n {
			seen <- l.add(value.Int(i))
		}
	}()
	want := uint32(0)
	for i := range seen {
		if got := *l.at(i); i != want || got != value.Value(value.Int(i)) {
			t.Fatalf("element %d is %v, want number %d", i, got, want)
		}
		want++
	}
}

// TestNumbers checks that every value has one number, whoever asks first, and that there is
// no gap between the numbers.
func TestNumbers(t *testing.T) {
	const n = 3 * pageSize
	var ns numbers
	var got [4][n]uint32
	var wg sync.WaitGroup
	for i := range got {
		wg.Go(func() {
			for _, j := range rand.Perm(n) {
				got[i][j] = ns.of(value.Int(j))
			}
		})
	}
	wg.Wait()
	for i := range got {
		if got[i] != got[0] {
			t.Fatal("two workers got different numbers")
		}
	}
	for j, i := range got[0] {
		if ns.value(i) != value.Value(value.Int(j)) {
			t.Errorf("the value %d is %v", i, ns.value(i))
		}
	}
	slices.Sort(got[0][:])
	for i, j := range got[0] {
		if int(j) != i {
			t.Fatalf("there is no number %d", i)
		}
	}
}

// TestStoreLimit checks that a search ends when there is no number left for another value, also among the initial states, and still looks at
// the states that it has.
func TestStoreLimit(t *testing.T) {
	defer func(m uint32) { maxNumbers = m }(maxNumbers)
	// There is no state with more steps, since no step finds one.
	for init, depth := range map[string]int{"x' = 0": 299, "nondet a = 0.to(9999).oneOf() x' = a": 0} {
		p, err := program(t, "module main { var x: int action init = "+init+" action step = x' = x + 1 val inv = x < 100000 val seen = x == 0 }", "inv", "seen")
		if err != nil {
			t.Fatal(err)
		}
		maxNumbers = 300
		r, g, err := Visit(t.Context(), p, Options{Invariants: []int{2}, Observations: []int{3}})
		if err != nil || g != nil || r.Complete || r.Limit != StoreLimit || r.States != 300 || r.Depth != depth || len(r.Violated) > 0 || r.Reached[3] == nil {
			t.Errorf("%s: %+v, error %v", init, r, err)
		}
	}
	var ns numbers
	for i := range uint32(400) {
		want := i
		if i >= maxNumbers {
			want = noNumber
		}
		if got := ns.of(value.Int(i)); got != want {
			t.Fatalf("%d has the number %d, want %d", i, got, want)
		}
	}
	if got := ns.of(value.Int(299)); got != 299 {
		t.Errorf("a full list has forgotten a number, and says %d", got)
	}
}
