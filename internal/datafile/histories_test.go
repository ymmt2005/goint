package datafile

import (
	"context"
	"encoding/json/v2"
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/specgen"
)

// graph is a random graph. State i goes to the states next[i], and has the kind kinds[i].
type graph struct {
	next  [][]int
	kinds []int
}

// newGraph returns a graph with at most so many states.
func newGraph(seed uint64, most int) *graph {
	r := rand.New(rand.NewPCG(seed, 1))
	g := &graph{}
	n := 1 + r.IntN(most)
	kinds := 1 + r.IntN(n)
	for range n {
		var next []int
		for to := range n {
			if to > 0 && r.IntN(2*n) < 3 {
				next = append(next, to)
			}
		}
		g.next = append(g.next, next)
		g.kinds = append(g.kinds, r.IntN(kinds))
	}
	return g
}

// spec writes the graph as a spec. State i has the variables a = i / 4 and b = i % 4, so the numbers of the states are the order of their values. seed decides on what has no meaning: the order
// of the declarations, the assignments and the actions, how often each action is there, and which module has a variable.
func (g *graph) spec(seed uint64) string {
	r := rand.New(rand.NewPCG(seed, 2))
	mixed := func(sep string, parts ...string) string {
		r.Shuffle(len(parts), func(i, j int) { parts[i], parts[j] = parts[j], parts[i] })
		return strings.Join(parts, sep)
	}
	// Each variable can also belong to another module, with or without a prefix.
	name, imports := map[string]string{"a": "a", "b": "b", "kind": "kind", "same": "same"}, []string(nil)
	var modules, vars []string
	// setter has the actions of those that belong to another module.
	setter := map[string]string{}
	for _, v := range []string{"a", "b", "kind", "same"} {
		typ := "int"
		if v == "same" {
			typ = "str"
		}
		switch r.IntN(3) {
		case 0:
			vars = append(vars, "var "+v+": "+typ)
			continue
		case 1:
			imports = append(imports, "import of_"+v+".*")
		case 2:
			prefix := string(rune('a'+r.IntN(26))) + "_" + v
			imports = append(imports, "import of_"+v+" as "+prefix)
			name[v] = prefix + "::" + v
		}
		setter[v] = strings.TrimSuffix(name[v], v) + "set_" + v
		modules = append(modules, "module of_"+v+" {\n  var "+v+": "+typ+"\n  action set_"+v+"(x) = "+v+"' = x\n}\n")
	}
	set := func(v, to string) string {
		if s := setter[v]; s != "" {
			return s + "(" + to + ")"
		}
		return v + "' = " + to
	}
	var steps []string
	for from, next := range g.next {
		for _, to := range next {
			for range 1 + r.IntN(2) {
				steps = append(steps, "    all { "+mixed(", ", fmt.Sprintf("4 * %s + %s == %d", name["a"], name["b"], from), set("a", strconv.Itoa(to/4)), set("b", strconv.Itoa(to%4)),
					set("kind", strconv.Itoa(g.kinds[to])), set("same", name["same"]))+" },\n")
			}
		}
	}
	if len(steps) == 0 {
		steps = []string{"    all { false, " + set("a", "0") + ", " + set("b", "0") + ", " + set("kind", "0") + ", " + set("same", name["same"]) + " },\n"}
	}
	return mixed("", modules...) + "module main {\n  " + mixed("\n  ", slices.Concat(vars, imports, []string{
		"action historyInit = all { " + mixed(", ", set("a", "0"), set("b", "0"), set("kind", strconv.Itoa(g.kinds[0])), set("same", `"x"`)) + " }",
		"action historyStep = any {\n" + mixed("", steps...) + "  }"})...) + "\n}"
}

// runs is the rule as manual/src/data-files.md has it, in the simplest form: among all shortest ways to a state with a new kind, the one whose states come first.
func (g *graph) runs() [][]int {
	covered := map[int]bool{g.kinds[0]: true}
	// way returns the first way with n steps to a new kind.
	var way func(from, n int) []int
	way = func(from, n int) []int {
		for _, to := range g.next[from] {
			if n == 1 {
				if !covered[g.kinds[to]] {
					return []int{to}
				}
				continue
			}
			if rest := way(to, n-1); rest != nil {
				return append([]int{to}, rest...)
			}
		}
		return nil
	}
	nearest := func(from int) []int {
		// A shortest way has no state twice.
		for n := 1; n < len(g.next); n++ {
			if w := way(from, n); w != nil {
				return w
			}
		}
		return nil
	}
	return g.again(covered, nearest)
}

// again goes on to the nearest state with a new kind, again and again.
func (g *graph) again(covered map[int]bool, nearest func(from int) []int) (runs [][]int) {
	for {
		run := []int{0}
		for w := nearest(0); w != nil; w = nearest(run[len(run)-1]) {
			covered[g.kinds[w[len(w)-1]]] = true
			run = append(run, w...)
		}
		if len(run) == 1 {
			return runs
		}
		runs = append(runs, run)
	}
}

// quickRuns is runs for larger graphs. It starts a new search every time.
func (g *graph) quickRuns() [][]int {
	covered := map[int]bool{g.kinds[0]: true}
	nearest := func(start int) []int {
		ways := map[int][]int{start: {}}
		for queue := []int{start}; len(queue) > 0; queue = queue[1:] {
			for _, to := range g.next[queue[0]] {
				if ways[to] != nil {
					continue
				}
				ways[to] = append(slices.Clone(ways[queue[0]]), to)
				if !covered[g.kinds[to]] {
					return ways[to]
				}
				queue = append(queue, to)
			}
		}
		return nil
	}
	return g.again(covered, nearest)
}

func makeText(t *testing.T, text string, histories bool) (*Data, error) {
	t.Helper()
	return Make(t.Context(), Options{File: "main.qnt", Module: "main", Histories: histories, Read: func(string) ([]byte, error) { return []byte(text), nil }})
}

func TestChooseByRule(t *testing.T) {
	const parts, seeds = 8, 1700
	var counts [parts]map[int]int
	t.Run("graphs", func(t *testing.T) {
		for part := range parts {
			t.Run(strconv.Itoa(part), func(t *testing.T) {
				t.Parallel()
				counts[part] = map[int]int{}
				for seed := part; seed < seeds; seed += parts {
					counts[part][chooseByRule(t, uint64(seed))]++
				}
			})
		}
	})
	lengths := map[int]int{}
	for _, c := range counts {
		for n, times := range c {
			lengths[n] += times
		}
	}
	t.Logf("specs by how many histories they have: %v", lengths)
	if lengths[2]+lengths[3] < 100 {
		t.Error("too few have several histories")
	}
}

// chooseByRule checks one graph, and returns how many histories it has.
func chooseByRule(t *testing.T, seed uint64) int {
	t.Helper()
	var g *graph
	var want [][]int
	if seed < 1500 {
		g = newGraph(seed, 10)
		want = g.runs()
		if quick := g.quickRuns(); fmt.Sprint(quick) != fmt.Sprint(want) {
			t.Fatalf("seed %d: the quick way gives %v, want %v", seed, quick, want)
		}
	} else {
		g = newGraph(seed, 80)
		want = g.quickRuns()
	}
	var first string
	for order := range uint64(2) {
		text := g.spec(order)
		if again := g.spec(order); again != text {
			t.Fatalf("seed %d gives two specs", seed)
		}
		d, err := makeText(t, text, true)
		if len(want) == 0 {
			if err == nil || !strings.Contains(err.Error(), "has no histories") {
				t.Fatalf("seed %d: got %v, %v, and there is no other kind", seed, d, err)
			}
			continue
		}
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		if first == "" {
			first = string(d.JSON)
		}
		if string(d.JSON) != first {
			t.Fatalf("seed %d: another order in the spec gives other histories:\n%s\n%s", seed, first, d.JSON)
		}
		var file struct {
			Version   int                `json:"version"`
			Histories [][]map[string]any `json:"histories"`
		}
		if err := json.Unmarshal(d.JSON, &file); err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, d.JSON)
		}
		var got [][]int
		for _, h := range file.Histories {
			state := map[string]any{}
			var run []int
			for i, changed := range h {
				if want := []string{"a", "b", "same"}; i == 0 && !slices.Equal(slices.Sorted(maps.Keys(changed)), want) {
					t.Fatalf("seed %d: the first state has %v", seed, changed)
				}
				if i > 0 {
					for name, v := range changed {
						if state[name] == v {
							t.Fatalf("seed %d: %s is there, and has not changed", seed, name)
						}
					}
				}
				maps.Copy(state, changed)
				run = append(run, int(4*state["a"].(float64)+state["b"].(float64)))
			}
			got = append(got, run)
		}
		if fmt.Sprint(got) != fmt.Sprint(want) || file.Version != 1 {
			t.Fatalf("seed %d: got %v, want %v\n%s", seed, got, want, text)
		}
	}
	return len(want)
}

// graphOf returns the graph of the module main of a text.
func graphOf(t *testing.T, text string) *check.Graph {
	t.Helper()
	p, m, err := specgen.Load(map[string]string{"main.qnt": text})
	if err != nil {
		t.Fatal(err)
	}
	program, err := compile.Module(p, m, []string{initName, stepName}, nil)
	if err != nil {
		t.Fatal(err)
	}
	_, g, err := check.Visit(t.Context(), program, check.Options{})
	if err != nil {
		t.Fatal(err)
	}
	return g
}

// TestChooseLarge checks that the choice does not take time with the square of the number of states, and that it can be stopped. In each graph, every state has a kind of its own.
func TestChooseLarge(t *testing.T) {
	const states = 1 << 14
	for name, step := range map[string]string{
		"a tree":                "any { go(2 * n), go(2 * n + 1) }",
		"a tree with a way up":  "any { go(2 * n), go(2 * n + 1), all { n > 1, go(n / 2) } }",
		"a line":                "go(n + 1)",
		"a star":                "{ nondet x = 2.to(N).oneOf() all { n == 1, go(x) } }",
		"a star with ways back": "any { { nondet x = 2.to(N).oneOf() all { n == 1, go(x) } }, all { n > 1, go(1) } }",
		// After the first history, every other one ends in a part with nothing new.
		"a tail for all": "any { { nondet x = 2.to(N / 2).oneOf() all { n == 1, go(x) } }, all { n > 1, n <= N / 2, go(N / 2 + 1) }, all { n > N / 2, go(n + 1) } }",
		"many ways":      "{ nondet x = 1.to(8).oneOf() go((n * (2 * x + 1) + x) % N + 1) }",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			g := graphOf(t, fmt.Sprintf(`module main {
  pure val N = %d
  var n: int
  action historyInit = n' = 1
  action go(x) = all { x <= N, n' = x }
  action historyStep = %s
}`, states, step))
			looks, end := 0, 0
			stop := func() error {
				if looks++; looks == end {
					return errors.New("the end")
				}
				return nil
			}
			runs, kinds, err := choose(stop, g, 0)
			if err != nil || kinds != g.Len() || kinds < states/2 {
				t.Fatalf("got %d kinds from %d states, %v", kinds, g.Len(), err)
			}
			// This is the least that it can need: each step once, and each state of a run.
			steps := 0
			for i := range uint32(g.Len()) {
				steps += len(g.Next(i))
			}
			for _, r := range runs {
				steps += len(r)
			}
			work := looks * 1024
			t.Logf("%d states with %d steps in the graph and the runs, %.1f looks at each", g.Len(), steps, float64(work)/float64(steps))
			if work > 5*steps {
				t.Errorf("%d looks at %d steps", work, steps)
			}
			for _, end = range []int{1, 3, looks} {
				looks = 0
				if _, _, err := choose(stop, g, 0); err == nil {
					t.Errorf("it did not stop at look %d", end)
				}
			}
		})
	}
}

// longHistories is a spec with 2 * n + 2 states, in which each new kind needs the whole way from the start. So the histories have about n * n / 2 states.
func longHistories(n int) string {
	return fmt.Sprintf(`module main {
  var n: int
  var done: bool
  var kind: (int, bool)
  action historyInit = all { n' = 0, done' = false, kind' = (0, false) }
  action historyStep = any {
    all { not(done), n < %d, n' = n + 1, done' = false, kind' = (n + 1, false) },
    all { not(done), n' = n, done' = true, kind' = (n, true) },
  }
}`, n)
}

// TestLongHistories checks that long histories end at the limit on the memory and with the context.
func TestLongHistories(t *testing.T) {
	text := longHistories(8000)
	read := func(string) ([]byte, error) { return []byte(text), nil }
	o := Options{File: "main.qnt", Histories: true, Read: read, MaxHeap: 100_000_000}
	_, err := Make(t.Context(), o)
	if !limited(err) {
		t.Errorf("got %v, want the limit on the memory", err)
	}

	// Each of the two parts looks at the way to stop.
	g := graphOf(t, text)
	kind := slices.Index(g.Vars, kindName)
	never := func() error { return nil }
	runs, _, err := choose(never, g, kind)
	if err != nil {
		t.Fatal(err)
	}
	looks := 0
	stop := func() error {
		if looks++; looks > 5 {
			return context.Canceled
		}
		return nil
	}
	if _, _, err := choose(stop, g, kind); err != context.Canceled {
		t.Errorf("choose: got %v", err)
	}
	looks = 0
	var histories []run
	for _, r := range runs {
		histories = append(histories, run{states: r})
	}
	w := &writer{stop: stop}
	if _, err := w.file("histories", "", func() { w.runs(g, g.Calls, g.Vars, kind, histories) }); err != context.Canceled {
		t.Errorf("the writer: got %v", err)
	}
}

// TestLongText checks that goint stops while it writes a long text of small values, however the spec makes it.
func TestLongText(t *testing.T) {
	// Each of these texts would have about 80 MB.
	const large = "1.to(10).map(i => (i, 1.to(1000000)))"
	const history = "module main {\n  var n: %s\n  var kind: int\n  action historyInit = all { n' = %s, kind' = 0 }\n  action historyStep = all { n' = %s, kind' = 1 }\n}"
	const set = "Set[(int, Set[int])]"
	for name, text := range map[string]string{
		"one table":         "module main {\n  pure val cases = " + large + "\n}",
		"several tables":    "module main {\n  pure val cases = { a: Set(1), b: " + large + " }\n}",
		"one case":          "module main {\n  pure val cases = [" + large + "]\n}",
		"the first state":   fmt.Sprintf(history, set, large, "Set()"),
		"a later state":     fmt.Sprintf(history, set, "Set()", large),
		"a list of a state": fmt.Sprintf(history, "List["+set+"]", "["+large+"]", "[]"),
	} {
		// The rest needs less than this.
		o := Options{File: "main.qnt", Histories: strings.Contains(text, "history"), Read: func(string) ([]byte, error) { return []byte(text), nil }, MaxHeap: 200_000_000}
		if _, err := Make(t.Context(), o); !limited(err) {
			t.Errorf("%s: got %v, want the limit on the memory", name, err)
		}
	}

	// The writer stops at the first byte too much, and needs little more than the text until then.
	const most = 10_000_000
	v := graphOf(t, fmt.Sprintf(history, "Set[int]", "1.to(5000000).exclude(Set(7))", "Set()"))
	n, _ := v.Value(0, slices.Index(v.Vars, "n"))
	for name, write := range map[string]func(w *writer){
		"a value": func(w *writer) { w.value(n) },
		"runs": func(w *writer) {
			w.runs(v, v.Calls, v.Vars, slices.Index(v.Vars, kindName), []run{{states: []uint32{0, 1}}})
		},
	} {
		w := &writer{stop: func() error { return nil }, most: most}
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		_, err := w.text("", func() { write(w) })
		runtime.ReadMemStats(&after)
		if used := after.TotalAlloc - before.TotalAlloc; !limited(err) || used > 4*most {
			t.Errorf("%s: got %v after %d bytes", name, err, used)
		}
	}
}

// TestNewWriter checks each of the limits alone.
func TestNewWriter(t *testing.T) {
	ended, cancel := context.WithCancel(t.Context())
	cancel()
	for _, c := range []struct {
		ctx  context.Context
		heap uint64
		want error
	}{{t.Context(), 0, nil}, {t.Context(), 1 << 40, nil}, {t.Context(), 1, &LimitError{Limit: check.HeapLimit}}, {ended, 0, context.Canceled}, {ended, 1 << 40, context.Canceled}} {
		w, end := newWriter(c.ctx, Options{MaxHeap: c.heap})
		if err := w.stop(); fmt.Sprint(err) != fmt.Sprint(c.want) || w.most != c.heap/3 {
			t.Errorf("with a heap of %d: got %v and %d bytes, want %v", c.heap, err, w.most, c.want)
		}
		end()
	}
}

// limited reports whether an error says that goint stopped at the limit on the memory.
func limited(err error) bool {
	var l *LimitError
	return errors.As(err, &l) && l.Limit == check.HeapLimit
}

// TestWriter checks that the parts of a text come together right, for values around the size of a part, and that the limit is exact.
func TestWriter(t *testing.T) {
	never := func() error { return nil }
	for _, size := range []int{0, 1, partSize - 3, partSize - 2, partSize - 1, partSize, partSize + 1, 2 * partSize, 5*partSize + 7} {
		var want strings.Builder
		write := func(w *writer) func() {
			return func() {
				want.Reset()
				for i := range 4 {
					long := strings.Repeat(strconv.Itoa(i), size)
					w.put("<")
					w.add([]byte(long))
					w.string(long)
					w.put(">")
					fmt.Fprintf(&want, "<%s%q>", long, long)
				}
			}
		}
		w := &writer{stop: never}
		got, err := w.text("", write(w))
		if err != nil || string(got) != want.String() {
			t.Errorf("size %d: the text is wrong, %v", size, err)
		}
		for most, ok := range map[int]bool{len(got): true, len(got) - 1: false} {
			w := &writer{stop: never, most: uint64(most)}
			if _, err := w.text("", write(w)); (err == nil) != ok {
				t.Errorf("size %d, %d bytes with the limit %d: got %v", size, len(got), most, err)
			}
		}
	}
}

// countdown is a context that ends when somebody has looked at it so many times.
type countdown struct {
	context.Context
	left atomic.Int64
}

func (c *countdown) Err() error {
	if c.left.Add(-1) < 0 {
		return context.Canceled
	}
	return nil
}

// TestInterrupted ends the context at each point where goint looks at it, up to the last one. No point may give data.
func TestInterrupted(t *testing.T) {
	// With several workers, the number of looks depends on chance.
	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(1))
	for name, text := range map[string]string{"kind": longHistories(200), "pairs": strings.Replace(longPairs(200), "  action go", "  //goint:mutant never\n  //@breaks small\n  //@- n + 1\n  //@+ 1 + n\n  action go", 1)} {
		t.Run(name, func(t *testing.T) {
			const most = 1 << 40
			o := Options{File: "main.qnt", Histories: true, Read: func(string) ([]byte, error) { return []byte(text), nil }}
			after := func(looks int64) (*Data, int64, error) {
				c := &countdown{Context: t.Context()}
				c.left.Store(looks)
				d, err := Make(c, o)
				return d, looks - c.left.Load(), err
			}
			d, looks, err := after(most)
			if err != nil {
				t.Fatal(err)
			}
			// It looks at each part of the text.
			if parts := int64(len(d.JSON) / partSize); parts < 3 || looks < parts {
				t.Errorf("only %d looks for %d parts", looks, parts)
			}
			for n := range looks {
				if d, _, err := after(n); err != context.Canceled {
					t.Errorf("at look %d of %d: got %v, %v", n, looks, d != nil, err)
				}
			}
			if _, _, err := after(looks); err != nil {
				t.Errorf("after the last look: got %v", err)
			}
			t.Logf("%d looks", looks)
		})
	}
}

// TestSameHistories checks that the number of workers changes nothing, also not in the note about a call that can lead to different states. In the last spec, each state has such a call.
func TestSameHistories(t *testing.T) {
	const text = `module main {
  var at: int -> int
  var kind: (int, bool)
  action historyInit = all { at' = 1.to(4).mapBy(_ => 0), kind' = (0, false) }
  action historyStep = {
    nondet i = 1.to(4).oneOf()
    nondet n = Set(1, 2).oneOf()
    all { at.get(i) + n <= 5, at' = at.setBy(i, x => x + n), kind' = (at.keys().fold(n, (s, k) => s + at.get(k)), i > 2) }
  }
}`
	pairs := strings.ReplaceAll(regexp.MustCompile(`, kind' = .*\n`).ReplaceAllString(text, " }\n"), "  var kind: (int, bool)\n", "")
	const unclear = "module main {\n  var n: int\n  action go(k) = any { n' = n + 1, n' = n + 2 }\n  action historyInit = n' = 0\n  action historyStep = all { n < 3000, go(n) }\n}"
	for name, text := range map[string]string{"kind": text, "pairs": pairs, "unclear": unclear} {
		var want string
		for i, workers := range []int{1, 2, 3, 8, 16} {
			t.Run(name+"/"+strconv.Itoa(workers), func(t *testing.T) {
				defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(workers))
				d, err := makeText(t, text, true)
				if err != nil {
					t.Fatal(err)
				}
				if i == 0 {
					want = fmt.Sprintf("%s %q", d.JSON, d.Notes)
				}
				if fmt.Sprintf("%s %q", d.JSON, d.Notes) != want {
					t.Error("the histories or the notes differ from those with one worker")
				}
			})
		}
	}
}
