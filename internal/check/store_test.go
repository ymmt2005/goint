package check

import (
	"fmt"
	"maps"
	"math/bits"
	"math/rand/v2"
	"slices"
	"sync"
	"testing"

	"github.com/ymmt2005/goint/internal/core"
	"github.com/ymmt2005/goint/internal/exec"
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

// TestIndex checks that an index finds everything, and hardly ever looks at anything else. This does not show in a result, but makes it slow.
func TestIndex(t *testing.T) {
	const n = 100_000
	hash := func(i uint32) uint64 {
		_, h := split(uint64(i))
		return h
	}
	var x index
	looks := 0
	for i := range uint32(n) {
		if _, ok := x.find(hash(i), func(p uint32) bool { looks++; return p == i }); ok {
			t.Fatalf("%d is there before anybody added it", i)
		}
		x.add(hash(i), i, hash)
	}
	if looks > n/4 {
		t.Errorf("%d looks for %d numbers that are not there", looks, n)
	}
	looks = 0
	for i := range uint32(n) {
		if p, ok := x.find(hash(i), func(p uint32) bool { looks++; return p == i }); !ok || p != i {
			t.Fatalf("%d is at %d, %v", i, p, ok)
		}
	}
	if looks > n*5/4 {
		t.Errorf("%d looks for %d numbers", looks, n)
	}
	if s := len(x.slots.Load().places); s > n*16/7+8 {
		t.Errorf("%d slots for %d numbers", s, n)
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

// TestLayout packs the largest and random numbers into fields of all widths.
func TestLayout(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	for range 3000 {
		widths := make([]uint8, r.IntN(40))
		most := 1 + r.IntN(33)
		total := 0
		for i := range widths {
			widths[i] = uint8(r.IntN(most))
			if r.IntN(10) == 0 {
				widths[i] = 32
			}
			total += int(widths[i])
		}
		l := newLayout(widths)
		// At most one word can be half empty.
		if l.words > total/16+1 {
			t.Errorf("%v: %d words for %d bits", widths, l.words, total)
		}
		row, got := make([]uint32, len(widths)), make([]uint32, len(widths))
		for _, full := range []bool{true, false} {
			for i, w := range widths {
				row[i] = uint32(uint64(1)<<w - 1)
				if !full {
					row[i] &= r.Uint32()
				}
			}
			packed := make([]uint32, l.words)
			l.pack(packed, row)
			if l.unpack(got, packed); !slices.Equal(got, row) || !l.fits(row) || !l.equal(packed, row) {
				t.Fatalf("%v: %v became %v", widths, row, got)
			}
			for i, w := range widths {
				old := row[i]
				if row[i] ^= 1; w > 0 && l.equal(packed, row) {
					t.Fatalf("%v: a change of %d does not count", widths, i)
				}
				if row[i] = uint32(uint64(1) << w); w < 32 && l.fits(row) {
					t.Fatalf("%v: %d has more bits than it can", widths, i)
				}
				row[i] = old
			}
		}
	}
}

// TestStore adds rows whose numbers need more and more bits, from several workers, while
// others read, and compares everything with a map.
func TestStore(t *testing.T) {
	for _, c := range [][2]int{{0, 1}, {1, 1}, {1, 300}, {3, 0}, {3, 2}, {20, 77}} {
		vars, branches := c[0], c[1]
		t.Run(fmt.Sprint(vars, " ", branches), func(t *testing.T) {
			s := newStore(vars, branches)
			r := rand.New(rand.NewPCG(1, uint64(vars)))
			var level []ref
			want := map[ref][]uint32{}
			branchOf := map[ref]int{}
			rowOf := func(r ref) []uint32 {
				row := make([]uint32, vars)
				l, packed := s.packed(r)
				l.unpack(row, packed)
				return row
			}
			for depth := range 34 {
				var rows [][]uint32
				for range 3000 {
					row := make([]uint32, vars)
					for i := range row {
						// The variables grow at different times.
						row[i] = uint32(r.Uint64N(1 << max(0, min(32, depth-i))))
					}
					rows = append(rows, row)
				}
				at := make([][]ref, 4)
				isNew := make([][]bool, 4)
				var wg sync.WaitGroup
				for w := range at {
					wg.Go(func() {
						for i, row := range rows {
							a, n := s.add(row, step{branch: uint32(i * branches / len(rows)), nth: uint32(i)})
							at[w], isNew[w] = append(at[w], a), append(isNew[w], n)
							if len(level) > 0 {
								if old := level[i%len(level)]; !slices.Equal(rowOf(old), want[old]) {
									t.Errorf("%d is %v, want %v", old, rowOf(old), want[old])
								}
							}
						}
					})
				}
				wg.Wait()
				before := len(want)
				news := 0
				var first []ref
				for i, row := range rows {
					a := at[0][i]
					if old, ok := want[a]; ok && !slices.Equal(old, row) {
						t.Fatalf("%v and %v have the same place", old, row)
					} else if !ok {
						first = append(first, a)
						branchOf[a] = i * branches / len(rows)
					}
					want[a] = row
					for w := range at {
						if at[w][i] != a {
							t.Fatalf("%v has the places %d and %d", row, a, at[w][i])
						}
						if isNew[w][i] {
							news++
						}
					}
				}
				if news != len(want)-before {
					t.Errorf("%d rows are new, want %d", news, len(want)-before)
				}
				parents := level
				level = s.next(parents)
				if !slices.Equal(level, first) {
					t.Fatalf("depth %d: the order is not that of one worker", depth)
				}
				for _, a := range level {
					if p, _ := s.origin(a); depth == 0 && p != noRef || depth > 0 && p != parents[0] {
						t.Fatalf("the parent of %d is %d", a, p)
					}
				}
			}
			distinct := map[string]bool{}
			for a, row := range want {
				if !slices.Equal(rowOf(a), row) {
					t.Fatalf("%d is %v, want %v", a, rowOf(a), row)
				}
				if _, branch := s.origin(a); branch != branchOf[a] {
					t.Fatalf("%d comes from the branch %d, want %d", a, branch, branchOf[a])
				}
				distinct[fmt.Sprint(row)] = true
			}
			if len(distinct) != len(want) {
				t.Errorf("%d places for %d rows", len(want), len(distinct))
			}
			for i, f := range s.layout.Load().fields[:vars] {
				most := uint32(0)
				for row := range maps.Values(want) {
					most = max(most, row[i])
				}
				if int(f.width) != bits.Len32(most) {
					t.Errorf("the variable %d has %d bits, but the largest number is %d", i, f.width, most)
				}
			}
		})
	}
}

// TestOrder checks that the first step to a state counts, and the first run of a branch,
// although another worker comes earlier with a later one.
func TestOrder(t *testing.T) {
	last := make([]ref, 10)
	for i := range last {
		last[i] = refOf(3, uint32(i))
	}
	at := func(from, branch, nth uint32) step { return step{from, branch, nth} }
	steps := []step{at(5, 0, 0), at(5, 0, 1), at(4, 2, 2), at(4, 1, 3), at(4, 1, 2), at(4, 2, 0)}
	s := newStore(1, 9)
	first := steps[0]
	for _, st := range steps {
		if st.before(first) {
			first = st
		}
		s.add([]uint32{7}, st)
		for i := range s.shards {
			for _, got := range s.shards[i].steps {
				if got != first {
					t.Errorf("after %+v: %+v, want %+v", st, got, first)
				}
			}
		}
	}
	level := s.next(last)
	if len(level) != 1 {
		t.Fatalf("the level is %v", level)
	}
	if parent, branch := s.origin(level[0]); parent != last[4] || branch != 1 {
		t.Errorf("the state comes from %d and the branch %d", parent, branch)
	}
	// An earlier place in a later level does not count.
	r, isNew := s.add([]uint32{7}, at(0, 0, 0))
	level = s.next(last)
	if parent, branch := s.origin(r); isNew || len(level) != 0 || parent != last[4] || branch != 1 {
		t.Errorf("%v, new %v, parent %d, branch %d", level, isNew, parent, branch)
	}

	s = newStore(2, 1)
	d := doneOf(s, []*exec.Branch{{Reads: []int{1}}})[0]
	for _, c := range []struct {
		row   []uint32
		place uint32
		ends  bool
		want  bool
	}{
		{[]uint32{1, 9}, 5, false, false},
		{[]uint32{2, 9}, 6, false, true},
		{[]uint32{2, 9}, 4, false, false},
		{[]uint32{3, 9}, 5, true, true},
		{[]uint32{3, 9}, 0, false, true},
		{[]uint32{3, 8}, 7, false, false},
		{[]uint32{4, 8}, 3, false, false},
		{[]uint32{4, 9}, 0, false, true},
	} {
		r, _ := s.add(c.row, step{})
		if got := d.before(r, c.row, c.place, nil); got != c.want {
			t.Errorf("%+v: got %v", c, got)
		}
		if c.ends {
			d.next()
		}
	}
}

// TestDoneGrows checks that a done still knows its values after its index has grown.
func TestDoneGrows(t *testing.T) {
	s := newStore(3, 1)
	d := doneOf(s, []*exec.Branch{{Reads: []int{0, 2}}})[0]
	memory := make([]uint32, 0, 3)
	for level := range uint32(3) {
		for i := range uint32(20000) {
			row := []uint32{i % 200, level, i / 200}
			r, _ := s.add(row, step{})
			if got := d.before(r, row, i, memory); got != (level > 0) {
				t.Fatalf("level %d, %v: got %v", level, row, got)
			}
		}
		d.next()
	}
}

func TestDoneOf(t *testing.T) {
	var branches []*exec.Branch
	for _, reads := range [][]int{{0}, {0, 1}, {1}, {0}, nil, {1}} {
		branches = append(branches, &exec.Branch{Reads: reads})
	}
	var got []string
	for _, d := range doneOf(newStore(2, 1), branches) {
		got = append(got, fmt.Sprint(d.reads, d.branches))
	}
	if want := []string{"[0] [0 3]", "[1] [2 5]", "[] [4]"}; !slices.Equal(got, want) {
		t.Errorf("got %q, want %q", got, want)
	}
}

// TestRuns counts how often each branch runs, since this does not show in a result. One
// worker takes the states in their order, so no branch runs twice on the same values.
func TestRuns(t *testing.T) {
	forModels(t, func(t *testing.T, p *core.Program, _ []int) {
		for _, noSkip := range []bool{false, true} {
			s, r, err := runSearch(t.Context(), p, Options{Workers: 1, noSkip: noSkip}, false)
			if err != nil {
				t.Fatal(err)
			}
			for i, b := range s.step {
				different := map[string]bool{}
				for k := range s.store.shards {
					for place := range s.store.shards[k].n {
						l, packed := s.store.packed(refOf(uint32(k), place))
						key := ""
						for _, v := range b.Reads {
							key += fmt.Sprint(l.fields[v].get(packed), " ")
						}
						different[key] = true
					}
				}
				want := len(different)
				if noSkip {
					want = r.States
				}
				if got := s.workers[0].ran[i]; got != want {
					t.Errorf("noSkip %v: branch %d, which reads %v, ran %d times in %d states, want %d", noSkip, i, b.Reads, got, r.States, want)
				}
			}
		}
	})
}

// TestStoreLimit checks that a search ends when the store has no space for another state,
// also among the initial ones, and still looks at those that it has.
func TestStoreLimit(t *testing.T) {
	defer func(m uint32) { maxPlaces = m }(maxPlaces)
	if last := refOf(shardCount-1, maxPlaces-1); last == noRef || refOf(shardCount-1, maxPlaces) != noRef {
		t.Errorf("the last state is %d", last)
	}
	for _, init := range []string{"x' = 0", "nondet a = 0.to(9999).oneOf() x' = a"} {
		p, err := program(t, "module main { var x: int action init = "+init+" action step = x' = x + 1 val inv = x < 100000 val seen = x == 0 }", "inv", "seen")
		if err != nil {
			t.Fatal(err)
		}
		maxPlaces = 3
		r, g, err := Visit(t.Context(), p, Options{Invariants: []int{2}, Observations: []int{3}})
		if err != nil || g != nil || r.Complete || r.Limit != StoreLimit || r.States < 3 || r.States > 3*shardCount || len(r.Violated) > 0 {
			t.Errorf("%s: %+v, error %v", init, r, err)
		}
		if init[0] == 'x' && r.Reached[3] == nil {
			t.Error("the first state does not count")
		}
	}
	s := newStore(1, 9)
	kept := 0
	for i := range uint32(5000) {
		at, isNew := s.add([]uint32{i}, step{nth: i})
		if (at == noRef) == isNew {
			t.Fatalf("%d is at %d, new %v", i, at, isNew)
		}
		if isNew {
			kept++
		}
		if again, isNew := s.add([]uint32{i}, step{nth: i}); again != at || isNew {
			t.Fatalf("%d is at %d, and then at %d", i, at, again)
		}
	}
	if want := int(maxPlaces) * shardCount; kept != want {
		t.Errorf("the store kept %d states, want %d", kept, want)
	}
}
