package search

import (
	"errors"
	"fmt"
	"slices"
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
	"github.com/ymmt2005/goint/internal/temporal/judge"
)

// These are the conditions of each process in a crashRing.
const (
	alive = iota
	holds
	canPass
	passes
	isLate
	perProcess
)

// crashRing has n processes that pass a token around. One of them can crash at any time, and then it can be late again and again. If it comes back, all can crash again.
func crashRing(n int, comesBack bool) *temporal.Graph {
	g := &temporal.Graph{Initial: []uint32{0}}
	// down is n if all are up.
	state := func(token, down, late int) uint32 { return uint32((token*(n+1)+(down+1)%(n+1))*2 + late) }
	for token := range n {
		for d := range n + 1 {
			for late := range 2 {
				down := (d + n) % (n + 1)
				set := temporal.NewSet(perProcess * n)
				for p := range n {
					if p != down {
						set.Add(perProcess*p + alive)
					} else if late == 1 {
						set.Add(perProcess*p + isLate)
					}
				}
				set.Add(perProcess*token + holds)
				if token != down {
					set.Add(perProcess*token + canPass)
				}
				pass := slices.Clone(set)
				pass.Add(perProcess*token + passes)
				kind := uint32(len(g.True))
				g.True = append(g.True, set, pass)
				var steps []uint32
				if token != down {
					steps = append(steps, state((token+1)%n, down, late), kind+1)
				}
				if down == n {
					for p := range n {
						steps = append(steps, state(token, p, 0), kind)
					}
				} else {
					steps = append(steps, state(token, down, 1-late), kind)
					if comesBack {
						steps = append(steps, state(token, n, 0), kind)
					}
				}
				judge.Add(g, kind, steps...)
			}
		}
	}
	return g
}

// about is a property of n processes. If it is an assumption, more says for which graphs each process can double the number of problems. If few is true, it says that this cannot be, since only few of them crash.
type about struct {
	name string
	of   func(n int) *temporal.Formula
	more doubles
	few  bool
}

type doubles int

const (
	// ifBack is so if "it never crashes" can become true again. Otherwise, the rule "settle" helps.
	ifBack doubles = iota + 1
	ever
)

// usual returns what people say about processes that can crash, as assumptions and as goals.
func usual() (assumptions, goals []about) {
	not, and, or, implies, always, eventually, inf := temporal.Not, temporal.And, temporal.Or, temporal.Implies, temporal.Always, temporal.Eventually, temporal.Infinitely
	c := func(p, what int) *temporal.Formula { return temporal.Cond(perProcess*p + what) }
	stays := func(p int) *temporal.Formula { return always(c(p, alive)) }
	weak := func(p int) *temporal.Formula { return temporal.WeakFair(c(p, canPass), c(p, passes)) }
	strong := func(p int) *temporal.Formula { return temporal.StrongFair(c(p, canPass), c(p, passes)) }
	each := func(name string, f func(p int) *temporal.Formula) about {
		return about{name: name, of: func(n int) *temporal.Formula { return forAll(n, f) }}
	}
	some := func(name string, f func(p int) *temporal.Formula) about {
		return about{name: name, of: func(n int) *temporal.Formula {
			return not(forAll(n, func(p int) *temporal.Formula { return not(f(p)) }))
		}}
	}
	one := func(name string, f *temporal.Formula) about {
		return about{name: name, of: func(int) *temporal.Formula { return f }}
	}
	pairs := func(name string, f func(p, q int) *temporal.Formula) about {
		return each(name, func(p int) *temporal.Formula { return forAll(p, func(q int) *temporal.Formula { return f(p, q) }) })
	}
	// An assumed leadsTo is not there, since each one doubles the number of nodes. For the problems, it is like "never late".
	assumptions = []about{
		each("fair", weak),
		each("fair if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), weak(p)) }),
		each("strongly fair if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), strong(p)) }),
		pairs("at most one crashes", func(p, q int) *temporal.Formula { return or(stays(p), stays(q)) }),
		pairs("if one crashes, the others do not", func(p, q int) *temporal.Formula { return implies(eventually(not(c(p, alive))), stays(q)) }),
		each("at most two crash", func(p int) *temporal.Formula {
			return forAll(p, func(q int) *temporal.Formula {
				return forAll(q, func(r int) *temporal.Formula { return or(stays(p), stays(q), stays(r)) })
			})
		}),
		some("one never crashes", stays),
		one("the first one never crashes", stays(0)),
		each("never late if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), always(not(c(p, isLate)))) }),
		each("never late for ever if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), inf(not(c(p, isLate)))) }),
		each("it crashes, or gets the token again and again", func(p int) *temporal.Formula { return or(eventually(not(c(p, alive))), inf(c(p, holds))) }),
		each("it never crashes if and only if it gets the token again and again", func(p int) *temporal.Formula { return temporal.Iff(stays(p), inf(c(p, holds))) }),
	}
	for i, more := range map[int]doubles{1: ifBack, 2: ifBack, 8: ever, 9: ifBack, 10: ifBack, 11: ifBack} {
		assumptions[i].more = more
	}
	for i := 3; i <= 5; i++ {
		assumptions[i].few = true
	}
	served := func(p int) *temporal.Formula { return temporal.LeadsTo(not(c(p, holds)), c(p, holds)) }
	passesOn := func(p int) *temporal.Formula { return temporal.LeadsTo(c(p, holds), not(c(p, holds))) }
	goals = []about{
		one("the first one gets the token", served(0)),
		one("the first one passes it on", implies(stays(0), passesOn(0))),
		each("each gets the token if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), served(p)) }),
		each("each passes it on if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), passesOn(p)) }),
		each("each passes it on again and again if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), inf(not(c(p, holds)))) }),
		each("each passes it on, or crashes", func(p int) *temporal.Formula { return or(passesOn(p), eventually(not(c(p, alive)))) }),
		some("one gets the token again and again", func(p int) *temporal.Formula { return inf(c(p, holds)) }),
		some("one never crashes", stays),
		each("none is late at the end", func(p int) *temporal.Formula { return inf(not(c(p, isLate))) }),
		one("the first one passes it on, or one crashes", or(inf(not(c(0, holds))), eventually(not(and(c(0, alive), c(1, alive)))))),
	}
	return assumptions, goals
}

// TestCombinations has all pairs of assumptions with all goals. Whatever comes together, the work must not grow with the number of ways to combine the processes. Only for the assumptions of which docs/temporal.md says that it does, at most one
// process crashes.
func TestCombinations(t *testing.T) {
	t.Parallel()
	assumptions, goals := usual()
	enough := errors.New("enough")
	const small, large = 5, 10
	for _, comesBack := range []bool{false, true} {
		graphs := map[int]*temporal.Graph{small: crashRing(small, comesBack), large: crashRing(large, comesBack)}
		for i, a := range assumptions {
			for _, b := range assumptions[i:] {
				// Without a limit on how many of them crash, some of these are too many problems.
				doubles := max(a.more, b.more)
				few := !a.few && !b.few && (doubles == ever || doubles == ifBack && comesBack)
				{
					name := fmt.Sprintf("%s, and %s, comes back: %t", a.name, b.name, comesBack)
					t.Run(name, func(t *testing.T) {
						t.Parallel()
						for _, goal := range goals {
							// work returns how many steps a proof has, or most if there are more. "Either" does not count, since each formula that is true anyway needs one.
							work := func(n, most int) (steps int) {
								f := temporal.And(a.of(n), b.of(n))
								if few {
									f = temporal.And(f, assumptions[3].of(n))
								}
								_, err := temporal.Decide(graphs[n], temporal.Implies(f, goal.of(n)), never, func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
									return search(g, f, stop, func(s temporal.Step) error {
										if s.Rule != temporal.Either {
											steps++
										}
										if steps >= most {
											return enough
										}
										return prove(s)
									})
								})
								if err != nil && !errors.Is(err, enough) {
									t.Errorf("%s, %d processes: %v", goal.name, n, err)
								}
								return steps
							}
							// If it grows like n^4, there are 16 times as many. If each process doubles it, there are 32 times as many.
							most := 20*work(small, 10_000) + 50
							if n := work(large, most); n >= most {
								t.Errorf("%s: more than %d steps", goal.name, most)
							}
						}
					})
				}
			}
		}
	}
}
