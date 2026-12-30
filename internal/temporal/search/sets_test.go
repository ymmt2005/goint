package search

import (
	"math/rand/v2"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// TestWantSet does the same with a wantSet and with a map.
func TestWantSet(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	var s wantSet
	for round := range 2_000 {
		in := map[want]bool{}
		// The number of terms grows and shrinks, as it does with forget.
		terms := 1 + r.IntN(40)
		some := func() want { return want{id(r.IntN(terms)), r.IntN(2) == 0} }
		all := make([]want, min(round, r.IntN(8)))
		for i := range all {
			all[i] = some()
			in[all[i]] = true
		}
		// The first one is empty from the start.
		if round > 0 || len(all) > 0 {
			s.fill(all)
		}
		for range r.IntN(20) {
			switch w := some(); r.IntN(3) {
			case 0:
				if added := s.add(w); added == in[w] {
					t.Fatalf("add(%v) says %v, but the set had it: %v", w, added, in[w])
				}
				in[w] = true
			case 1:
				s.remove(w)
				delete(in, w)
			}
			// 50 is more than there ever were.
			for i := range id(50) {
				for _, w := range []want{{i, false}, {i, true}} {
					if s.has(w) != in[w] {
						t.Fatalf("has(%v) = %v, want %v", w, !in[w], in[w])
					}
				}
			}
		}
	}
}

// TestFewestWithNotes has a formula that comes first only because of what is known: one of its cases is the opposite of another formula, or together with the problem it would solve a problem from before.
func TestFewestWithNotes(t *testing.T) {
	// All conditions come and go, so nothing is steady.
	g := &temporal.Graph{Initial: []uint32{0}, True: judge.Kinds(6)}
	judge.Add(g, 0, 1, 0)
	judge.Add(g, 1<<6-1, 0, 1<<6-1)
	s := newSearcher(g, func(int) error { return nil })
	term := func(c int) id { return s.of(temporal.Always(temporal.Cond(c))) }
	either := func(a, b int) want { return want{s.build(temporal.OpOr, []id{term(a), term(b)}), true} }
	yes := func(c int) want { return want{term(c), true} }
	no := func(c int) want { return want{term(c), false} }
	for name, c := range map[string]struct {
		more  want
		notes [][]want
		at    int
	}{
		"nothing known":      {yes(0), nil, 0},
		"opposite":           {no(3), nil, 1},
		"note":               {yes(0), [][]want{{yes(0), yes(3)}}, 1},
		"note, other order":  {yes(0), [][]want{{yes(3), yes(0)}}, 1},
		"two are missing":    {yes(0), [][]want{{yes(0), yes(3), yes(5)}}, 0},
		"opposite in a note": {yes(0), [][]want{{no(0), yes(3)}}, 0},
	} {
		p := s.problem(either(1, 2), either(3, 4), c.more)
		at, _, _, err := s.fewest(p, c.notes)
		if at != c.at || err != nil {
			t.Errorf("%s: fewest returns the place %d of %v, %v, want %d", name, at, p, err, c.at)
		}
	}
}
