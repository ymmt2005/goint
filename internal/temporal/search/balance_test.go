package search

import (
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
)

// TestBalance has a sample of all combinations of assumptions and goals, for several sizes, with the answer and the work for each. A change that is good for some of them can be very bad for others, such as one that is good for proofs, but makes the search for a violation slow.
//
// Do not just record new numbers if it fails: look at all that got worse, and compare the times with go run ./benchmark -against. UPDATE=1 writes the new numbers.
func TestBalance(t *testing.T) {
	t.Parallel()
	const file, enough = "testdata/balance.txt", 1000
	assumptions, goals, _ := usual()
	more, others := steered()
	assumptions, goals = append(assumptions, more...), append(goals, others...)
	goals = append(goals, about{name: "the second one never gets the token", of: func(int) *temporal.Formula {
		return temporal.Always(temporal.Not(temporal.Cond(perProcess + holds)))
	}})

	type row struct {
		name, answer string
		work         int
	}
	rows := make([]row, 240)
	r := rand.New(rand.NewPCG(3, 5))
	some := func(from []about, most int) (all []about) {
		for _, i := range r.Perm(len(from))[:1+r.IntN(most)] {
			all = append(all, from[i])
		}
		return all
	}
	names := func(all []about) string {
		var s []string
		for _, a := range all {
			s = append(s, a.name)
		}
		return strings.Join(s, "; ")
	}
	var wg sync.WaitGroup
	for i := range rows {
		n, back, assumed, shown := []int{6, 10, 14, 20}[i%4], i/4%2 == 0, some(assumptions, 4), some(goals, 3)
		wg.Go(func() {
			of := func(all []about) *temporal.Formula {
				return forAll(len(all), func(i int) *temporal.Formula { return all[i].of(n) })
			}
			answer, work := decideIn(crashRing(n, back), temporal.Implies(of(assumed), of(shown)), undecided, enough)
			rows[i] = row{fmt.Sprintf("%d processes, come back: %t | %s | %s", n, back, names(assumed), names(shown)), answer, work}
		})
	}
	wg.Wait()

	var now strings.Builder
	for _, r := range rows {
		fmt.Fprintf(&now, "%s | %s | %d\n", r.name, r.answer, r.work)
	}
	if os.Getenv("UPDATE") != "" {
		if err := os.WriteFile(file, []byte(now.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	text, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	before := strings.Split(strings.TrimSpace(strings.ReplaceAll(string(text), "\r", "")), "\n")
	if len(before) != len(rows) {
		t.Fatalf("%s has %d rows, want %d", file, len(before), len(rows))
	}
	known := []string{"true", "false"}
	was, is := 0, 0
	for i, r := range rows {
		cells := strings.Split(before[i], " | ")
		var work int
		if _, err := fmt.Sscan(cells[len(cells)-1], &work); err != nil {
			t.Fatal(err)
		}
		answer := cells[len(cells)-2]
		was, is = was+work, is+r.work
		switch {
		case strings.Join(cells[:len(cells)-2], " | ") != r.name:
			t.Fatalf("row %d is about %s, want %s", i+1, before[i], r.name)
		case slices.Contains(known, answer) && r.answer != answer:
			t.Errorf("%s: %s after %d questions, before it was %s after %d", r.name, r.answer, r.work, answer, work)
		case slices.Contains(known, r.answer) && r.work > work+work/2+20:
			t.Errorf("%s: %d questions, before it was %d", r.name, r.work, work)
		}
	}
	if is > was+was/20 {
		t.Errorf("%d questions for all of them, before it was %d", is, was)
	}
	t.Logf("%d questions, before it was %d", is, was)
}
