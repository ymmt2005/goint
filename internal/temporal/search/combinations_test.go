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
	crashed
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
						continue
					}
					set.Add(perProcess*p + crashed)
					if late == 1 {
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

// about is a property of n processes.
type about struct {
	name string
	of   func(n int) *temporal.Formula
	// doubles says for which graphs each process can double the work.
	doubles when
	// few is true if it says that only few of them crash, so nothing can double the work for each process.
	few bool
	// bits is true if it doubles the nodes, and not the problems. Then it does not help that only few of them crash.
	bits bool
}

type when int

const (
	_ when = iota
	// ifBack is so if "it never crashes" can become true again. Otherwise, the rule "settle" helps.
	ifBack
	ever
)

func (a about) twice(w when) about { a.doubles = w; return a }
func (a about) forFew() about      { a.few = true; return a }
func (a about) withBits() about    { a.bits = true; return a }

// is reports whether each process can double the work.
func (w when) is(comesBack bool) bool { return w == ever || w == ifBack && comesBack }

// usual returns what people say about processes that can crash, as assumptions and as goals. oneCrash is one of the assumptions.
func usual() (assumptions, goals []about, oneCrash about) {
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
	oneCrash = pairs("at most one crashes", func(p, q int) *temporal.Formula { return or(stays(p), stays(q)) }).forFew()
	assumptions = []about{
		each("fair", weak),
		each("fair if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), weak(p)) }).twice(ifBack),
		each("strongly fair if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), strong(p)) }).twice(ifBack),
		oneCrash,
		pairs("if one crashes, the others do not", func(p, q int) *temporal.Formula { return implies(eventually(not(c(p, alive))), stays(q)) }).forFew(),
		each("at most two crash", func(p int) *temporal.Formula {
			return forAll(p, func(q int) *temporal.Formula {
				return forAll(q, func(r int) *temporal.Formula { return or(stays(p), stays(q), stays(r)) })
			})
		}).forFew(),
		some("one never crashes", stays),
		one("the first one never crashes", stays(0)),
		each("each one crashes", func(p int) *temporal.Formula { return eventually(c(p, crashed)) }).twice(ifBack).withBits(),
		each("never late if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), always(not(c(p, isLate)))) }).twice(ever),
		each("never late for ever if it never crashes", func(p int) *temporal.Formula { return implies(stays(p), inf(not(c(p, isLate)))) }).twice(ifBack),
		each("it crashes, or gets the token again and again", func(p int) *temporal.Formula { return or(eventually(not(c(p, alive))), inf(c(p, holds))) }).twice(ifBack),
		each("it never crashes if and only if it gets the token again and again", func(p int) *temporal.Formula { return temporal.Iff(stays(p), inf(c(p, holds))) }).twice(ifBack),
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
		some("one never crashes", stays).twice(ifBack).withBits(),
		each("none is late at the end", func(p int) *temporal.Formula { return inf(not(c(p, isLate))) }),
		one("the first one passes it on, or one crashes", or(inf(not(c(0, holds))), eventually(not(and(c(0, alive), c(1, alive)))))),
	}
	return assumptions, goals, oneCrash
}

var errEnough = errors.New("enough")

// workOf returns how many steps and nodes for each state the proof or the search for a violation of a property has, or most if there are more. "Either" does not count, since each formula that is true anyway needs one.
func workOf(t *testing.T, g *temporal.Graph, f *temporal.Formula, most int) (work int) {
	_, err := temporal.Decide(g, f, never, func(g *temporal.Graph, f *temporal.Formula, stop temporal.Stop, prove func(temporal.Step) error) (*temporal.Loop, error) {
		return firstWay(g, f, stop, func(s temporal.Step) error {
			if s.Rule != temporal.Either {
				work++
			}
			if s.Rule == temporal.Paths {
				work += 1 << len(s.Nodes.Parts)
			}
			if work >= most {
				return errEnough
			}
			return prove(s)
		})
	})
	if err != nil && !errors.Is(err, errEnough) {
		t.Error(err)
	}
	return work
}

// staysSmall checks how the work for a property of n processes grows. of returns the property. If it grows like n^4, there are 16 times as many. If each process doubles it, there are 32 times as many.
func staysSmall(t *testing.T, name string, comesBack bool, of func(n int) *temporal.Formula) {
	const few, many = 5, 10
	most := 20*workOf(t, crashRing(few, comesBack), of(few), 100_000) + 50
	if n := workOf(t, crashRing(many, comesBack), of(many), most); n >= most {
		t.Errorf("%s: more than %d steps and nodes", name, most)
	}
}

// TestCombinations has all pairs of assumptions with all goals. Whatever comes together, the work must not grow with the number of ways to combine the processes. Only for the assumptions of which docs/temporal.md says that it does, at most one
// process crashes.
func TestCombinations(t *testing.T) {
	t.Parallel()
	assumptions, goals, oneCrash := usual()
	for _, comesBack := range []bool{false, true} {
		double := func(o about) bool { return o.doubles.is(comesBack) }
		for i, a := range assumptions {
			for _, b := range assumptions[i:] {
				if a.bits && double(a) || b.bits && double(b) {
					continue
				}
				// Without a limit on how many of them crash, some of these are too many problems.
				limited := !a.few && !b.few && (double(a) || double(b))
				t.Run(fmt.Sprintf("%s, and %s, comes back: %t", a.name, b.name, comesBack), func(t *testing.T) {
					t.Parallel()
					for i, goal := range goals {
						if double(goal) {
							continue
						}
						staysSmall(t, goal.name, comesBack, func(n int) *temporal.Formula {
							all := []*temporal.Formula{a.of(n), b.of(n)}
							if limited {
								all = append(all, oneCrash.of(n))
							}
							// The order must not matter, so try both.
							if i%2 == 1 {
								slices.Reverse(all)
							}
							return temporal.Implies(temporal.And(all...), goal.of(n))
						})
					}
				})
			}
		}
	}
}

// stays says that a process never crashes.
func stays(p int) *temporal.Formula { return temporal.Always(temporal.Cond(perProcess*p + alive)) }

// served says that a process gets the token again and again.
func served(p int) *temporal.Formula { return temporal.Infinitely(temporal.Cond(perProcess*p + holds)) }

// inTime says that a process is never late.
func inTime(p int) *temporal.Formula {
	return temporal.Always(temporal.Not(temporal.Cond(perProcess*p + isLate)))
}

var ordersOfThree = [][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}

// TestNestedCases has an assumption with several conditions in all forms. By itself, it leaves a choice for each process, but the others decide this. For that, goint must see all cases of the assumption at once.
func TestNestedCases(t *testing.T) {
	t.Parallel()
	and, or, not, implies := temporal.And, temporal.Or, temporal.Not, temporal.Implies
	_, _, oneCrash := usual()
	for name, form := range map[string]func(a, b, c *temporal.Formula) *temporal.Formula{
		"a and b implies c":           func(a, b, c *temporal.Formula) *temporal.Formula { return implies(and(a, b), c) },
		"a implies (b implies c)":     func(a, b, c *temporal.Formula) *temporal.Formula { return implies(a, implies(b, c)) },
		"not(a) or not(b) or c":       func(a, b, c *temporal.Formula) *temporal.Formula { return or(not(a), not(b), c) },
		"not(a and b and not(c))":     func(a, b, c *temporal.Formula) *temporal.Formula { return not(and(a, b, not(c))) },
		"not(a and not(not(b) or c))": func(a, b, c *temporal.Formula) *temporal.Formula { return not(and(a, not(or(not(b), c)))) },
		"not(c) implies not(a and b)": func(a, b, c *temporal.Formula) *temporal.Formula { return implies(not(c), not(and(a, b))) },
	} {
		for _, order := range ordersOfThree {
			t.Run(fmt.Sprint(name, order), func(t *testing.T) {
				t.Parallel()
				staysSmall(t, "each is in time if it never crashes", false, func(n int) *temporal.Formula {
					assumed := []*temporal.Formula{
						oneCrash.of(n),
						forAll(n, func(p int) *temporal.Formula { return form(stays(p), served(p), inTime(p)) }),
						forAll(n, func(p int) *temporal.Formula { return temporal.Iff(stays(p), served(p)) }),
					}
					return implies(and(assumed[order[0]], assumed[order[1]], assumed[order[2]]), forAll(n, func(p int) *temporal.Formula { return implies(stays(p), inTime(p)) }))
				})
			})
		}
	}
}

// TestFewDecideMany has an assumption with two cases, each of which decides all others: all processes crash, or none does. The usual order would begin with the others, and these double the work for each process.
func TestFewDecideMany(t *testing.T) {
	t.Parallel()
	and, or, not, implies := temporal.And, temporal.Or, temporal.Not, temporal.Implies
	for _, order := range ordersOfThree {
		t.Run(fmt.Sprint(order), func(t *testing.T) {
			t.Parallel()
			staysSmall(t, "each is in time if it never crashes", false, func(n int) *temporal.Formula {
				assumed := []*temporal.Formula{
					or(forAll(n, stays), forAll(n, func(p int) *temporal.Formula { return not(stays(p)) })),
					forAll(n, func(p int) *temporal.Formula { return implies(stays(p), served(p)) }),
					forAll(n, func(p int) *temporal.Formula { return or(inTime(p), served(p)) }),
				}
				return implies(and(assumed[order[0]], assumed[order[1]], assumed[order[2]]), forAll(n, func(p int) *temporal.Formula { return implies(stays(p), inTime(p)) }))
			})
		})
	}
}

// TestViolationFirst has a property that would fall into too many problems, but one of the first ones has a solution.
func TestViolationFirst(t *testing.T) {
	const n = 20
	f := temporal.Implies(forAll(n, func(p int) *temporal.Formula {
		return temporal.Implies(temporal.And(temporal.Always(temporal.Cond(perProcess*p+alive)), temporal.Infinitely(temporal.Cond(perProcess*p+holds))), temporal.Always(temporal.Not(temporal.Cond(perProcess*p+isLate))))
	}), temporal.Always(temporal.Not(temporal.Cond(isLate))))
	if loop, err := Decide(crashRing(n, false), f, never); loop == nil || err != nil {
		t.Error(loop, err)
	}
}

// TestSettleIsNoProblem has almost as many goals as the limit on the problems allows. "Settle" writes a problem in another way, so it must not count as another one.
func TestSettleIsNoProblem(t *testing.T) {
	const goals = 1700
	g := crashRing(5, false)
	// These conditions come after the others.
	a := func(i int) *temporal.Formula { return temporal.Cond(5*perProcess + 2*i) }
	b := func(i int) *temporal.Formula { return temporal.Cond(5*perProcess + 2*i + 1) }
	for i, set := range g.True {
		g.True[i] = temporal.NewSet(5*perProcess + 2*goals)
		copy(g.True[i], set)
		for j := range goals {
			// Both are true now and then, so none of them lasts.
			if i%3 == j%3 {
				g.True[i].Add(5*perProcess + 2*j)
				g.True[i].Add(5*perProcess + 2*j + 1)
			}
		}
	}
	fair := forAll(5, func(p int) *temporal.Formula {
		return temporal.Implies(temporal.Always(temporal.Cond(perProcess*p+alive)), temporal.WeakFair(temporal.Cond(perProcess*p+canPass), temporal.Cond(perProcess*p+passes)))
	})
	f := temporal.Implies(fair, forAll(goals, func(i int) *temporal.Formula {
		return temporal.Iff(temporal.Always(a(i)), temporal.Not(temporal.Eventually(temporal.Not(b(i)))))
	}))
	if _, err := Decide(g, f, never); err != nil {
		t.Error(err)
	}
}
