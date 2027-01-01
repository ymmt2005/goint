package mutant

import (
	"fmt"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/syntax"
)

// read reads the mutants of a source, and returns the error as text.
func read(t *testing.T, src string) ([]*Mutant, string) {
	t.Helper()
	f, err := syntax.Parse("m.qnt", src)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	ms, err := Read(f)
	if err != nil {
		return nil, err.Error()
	}
	return ms, ""
}

func texts(t *testing.T, src string) (out []string) {
	t.Helper()
	tokens, _, err := syntax.Tokens(src)
	if err != nil {
		t.Fatal(err)
	}
	for _, x := range tokens {
		out = append(out, x.Text)
	}
	return out
}

const (
	head = "module m {\n  var n: int\n  var s: str\n  action init = all { n' = 0, s' = \"\" }\n"
	step = "  action step = all { n < 2, n' = n + 1, s' = s }\n"
	tail = "}\n"
	one  = "  //goint:mutant one\n  //@breaks small\n"
)

func TestRead(t *testing.T) {
	for _, c := range []struct {
		name, body string
		// want has the changed line of each mutant.
		want []string
	}{
		{"replace", one + "  //@- n < 2\n  //@+ n < 3\n" + step, []string{"action step = all { n < 3 , n' = n + 1, s' = s }"}},
		{"take out", one + "  //@- n < 2,\n" + step, []string{"action step = all { n' = n + 1, s' = s }"}},
		{"other spaces", one + "  //@- n<2\n  //@+ n   <   3\n" + step, []string{"action step = all { n < 3 , n' = n + 1, s' = s }"}},
		{"tabs", "\t//goint:mutant\tone\n\t//@breaks\tsmall\n\t//@-\tn < 2,\n" + step, []string{"action step = all { n' = n + 1, s' = s }"}},
		{"several above the same code", one + "  //@- n < 2,\n\n  //goint:mutant two\n  //@breaks small\n  //@- n + 1\n  //@+ n + 2\n\n\n" + step,
			[]string{"action step = all { n' = n + 1, s' = s }", "action step = all { n < 2, n' = n + 2, s' = s }"}},
		{"several without a blank line", one + "  //@- n < 2,\n  //goint:mutant two\n  //@breaks small\n  //@- n + 1\n  //@+ n + 2\n" + step,
			[]string{"action step = all { n' = n + 1, s' = s }", "action step = all { n < 2, n' = n + 2, s' = s }"}},
		{"fewer lines", one + "  //@- { n < 2,\n  //@- n' = n + 1,\n  //@+ { n' = 5,\n" + strings.ReplaceAll(step, ", ", ",\n\n"), []string{"action step = all { n' = 5, s' = s }"}},
		{"more lines", one + "  //@- n < 2,\n  //@+ n < 2,\n  //@+ true,\n" + step, []string{"action step = all { n < 2, true, n' = n + 1, s' = s }"}},
		{"a comment after a blank line", one + "  //@- n < 2,\n\n  // Why.\n  /// The step.\n" + step, []string{"action step = all { n' = n + 1, s' = s }"}},
		{"between /// and the code", "  /// The step.\n" + one + "  //@- n < 2,\n" + step, []string{"action step = all { n' = n + 1, s' = s }"}},
		{"// in a string", one + "  //@- s' = s\n  //@+ s' = \"http://a\"\n" + step, []string{`action step = all { n < 2, n' = n + 1, s' = "http://a" }`}},
	} {
		t.Run(c.name, func(t *testing.T) {
			for _, end := range []string{"\n", "\r\n"} {
				ms, err := read(t, strings.ReplaceAll(head+c.body+tail, "\n", end))
				if err != "" {
					t.Fatal(err)
				}
				var got []string
				for _, m := range ms {
					src := m.Source()
					got = append(got, strings.Join(texts(t, src[strings.Index(src, "action step"):strings.LastIndex(src, "}")]), " "))
					if strings.Count(src, "\n") != strings.Count(m.Pos.File.Src, "\n") {
						t.Errorf("the lines move in\n%s", src)
					}
					if m.Module != "m" || !slices.Equal(m.Breaks, []string{"small"}) || m.Model != "" {
						t.Errorf("got %+v", m)
					}
				}
				var want []string
				for _, w := range c.want {
					want = append(want, strings.Join(texts(t, w), " "))
				}
				if !slices.Equal(got, want) {
					t.Errorf("got %q, want %q", got, want)
				}
			}
		})
	}

	ms, err := read(t, head+"  //goint:mutant  a \t b \n  //@model  big\n  //@breaks x, d::y ,z\n  //@- n < 2,\n"+step+tail)
	if err != "" {
		t.Fatal(err)
	}
	if m := ms[0]; m.Name != "a b" || m.Model != "big" || !slices.Equal(m.Breaks, []string{"x", "d::y", "z"}) || fmt.Sprint(m.Pos) != "m.qnt:5:3" {
		t.Errorf("got %+v", m)
	}
}

// TestProse has comments that are no mutants.
func TestProse(t *testing.T) {
	for _, c := range []string{
		"//-----------------------", "//- old", "//+ new", "//@param n", "//@ breaks", "// @breaks", "// See goint:mutant", "// a //goint:mutant b", "//goint", "// goint checks this",
		"/*\n" + one + "  //@- n < 2,\n*/", "/* //goint:mutant */", "/* goint:mutant */",
	} {
		if ms, err := read(t, head+c+"\n"+step+tail); len(ms) > 0 || err != "" {
			t.Errorf("%s: got %v and %q", c, ms, err)
		}
	}
}

func TestMistakes(t *testing.T) {
	const cut = "  //@- n < 2,\n"
	for _, c := range []struct{ body, want string }{
		// Other spellings.
		{"  // goint:mutant one\n" + step, "write //goint: like this"},
		{"  ///goint:mutant one\n" + step, "write //goint: like this"},
		{"  //Goint:mutant one\n" + step, "write //goint: like this"},
		{"  //goint :mutant one\n" + step, "write //goint: like this"},
		{"  //@goint:mutant one\n" + step, "write //goint: like this"},
		{"  //!goint:mutant one\n  //!@breaks small\n" + step, "write //goint: like this"},
		{"  //+goint:mutant one\n  //+@breaks small\n" + step, "write //goint: like this"},
		{"  //~ goint:mutant one\n  //~ @breaks small\n" + step, "write //goint: like this"},
		{"  //\ufe0fgoint:mutant one\n  //\ufe0f@breaks small\n" + step, "write //goint: like this"},
		{"  //\u00a0goint:mutant one\n  //\u00a0@breaks small\n" + step, "write //goint: like this"},
		{"  //\u3000goint:mutant one\n  //\u3000@breaks small\n" + step, "write //goint: like this"},
		{"  //\u200bgoint\u200b:mutant one\n" + step, "write //goint: like this"},
		{"  //goint:mutnat one\n  //@breaks small\n" + cut + step, "does not know //goint:mutnat"},
		{"  //goint:Mutant one\n  //@breaks small\n" + cut + step, "does not know //goint:Mutant"},
		{"  //goint: mutant one\n" + step, "does not know //goint:."},
		{"  //giont:mutant one\n  //@breaks small\n" + cut + step, "m.qnt:6:3: [goint] //@breaks belongs to a mutant"},
		{"  //giont:mutant one\n  //@model small\n" + step, "//@model belongs to a mutant"},
		{"  //goint:mutant one\n  //@break small\n" + cut + step, "does not know //@break."},
		{"  //goint:mutant one\n  //@ breaks small\n" + cut + step, "does not know //@."},
		// The name and the place.
		{"  //goint:mutant\n  //@breaks small\n" + cut + step, "needs the name"},
		{"  //goint:mutant one //@breaks small\n" + cut + step, "no // in it"},
		{one + cut + "\n" + one + cut + step, `another mutant "one", in line 5`},
		{one + cut + "\n  //goint:also one\n  //@- n + 1\n  //@+ n\n" + step, "does not know //goint:also."},
		{"  val a = 1 //goint:mutant one\n  //@breaks small\n" + cut + step, "needs a line of its own"},
		{"  val a = 1 //@- n < 2,\n" + step, "//@- belongs to a mutant"},
		// What belongs to a mutant.
		{"  //goint:mutant one\n" + cut + step, "needs a //@breaks"},
		{one + step, "needs a //@-"},
		{one + "  //@breaks small\n" + cut + step, "second //@breaks"},
		{one + cut + "  //@model m\n" + step, "must stand before the change"},
		{one + "  //@model a, b\n" + cut + step, "only one model"},
		{"  //goint:mutant one\n  //@breaks\n" + cut + step, `"" is none`},
		{"  //goint:mutant one\n  //@breaks a,\n" + cut + step, `"" is none`},
		{"  //goint:mutant one\n  //@breaks a b\n" + cut + step, `"a b" is none`},
		{"  //goint:mutant one\n  //@breaks a, a\n" + cut + step, "a twice"},
		// A line that is cut off or separate.
		{one + "\n" + cut + step, "//@- belongs to a mutant"},
		{one + cut + "\n  //@+ n < 3,\n" + step, "//@+ belongs to a mutant"},
		{one + cut + "  // @+ n < 3,\n" + step, "only comments with //@ in it"},
		{one + cut + "  /// The step.\n" + step, "only comments with //@ in it"},
		{one + cut + "  /* The step. */\n" + step, "only comments with //@ in it"},
		{one + "  //@-n < 2,\n" + step, "needs a space"},
		{"  //@+n < 2,\n" + step, "belongs to a mutant"},
		{one + "  //@+ n < 3\n" + step, "needs a //@- before it"},
		{one + "  //@- n < 2\n  //@+ n < 3\n  //@- n + 1\n" + step, "//@- comes before //@+"},
		{one + "  //@-\n" + step, "no code after //@-"},
		{one + "  //@- n < 2,\n  //@+\n" + step, "no code after //@+"},
		// The code.
		{one + "  //@- n < 4\n  //@+ n < 3\n" + step, "line 9 does not have the code"},
		{one + "  //@- n\n  //@+ 1\n" + step, "has the code after //@- 3 times"},
		{one + "  //@- n < 2\n  //@+ n<2\n" + step, "changes nothing"},
		{one + "  //@- n < 2\n  //@+ n < 3 // more\n" + step, "has a comment"},
		{one + "  //@- n < 2\n  //@+ \"n\n" + step, "this string has no end"},
		{one + "  //@- s' = \"a\n  //@- b\"\n  action step = all { n < 2, n' = n + 1, s' = \"a\nb\" }\n", "after //@- has a string that goes over several lines"},
		{one + "  //@- s' = s\n  //@+ s' = \"a\n  //@+ b\"\n" + step, "after //@+ has a string that goes over several lines"},
		{one + "  //@- #! old\n" + step, "after //@-: unexpected character"},
		{one + "  //@- n < 2\n  //@+ #! new\n  //@+ n < 3\n" + step, "after //@+: unexpected character"},
		{one + "  //@- n < 2\n  //@+ n <\n" + step, "is no Quint"},
		{one + cut + "  val a = 1\n" + step, "line 8 does not have"},
		{step + one + cut, "line 9 does not have"},
	} {
		if _, err := read(t, head+c.body+tail); !strings.Contains(err, c.want) {
			t.Errorf("%sgot %q, want %q", c.body, err, c.want)
		}
	}
	for _, src := range []string{one + "  //@- module\n  //@+ mod\n" + head + step + tail, head + step + tail + one + "  //@- a\n"} {
		if _, err := read(t, src); !strings.Contains(err, "must be in a module") {
			t.Errorf("got %q for\n%s", err, src)
		}
	}
}

// specs are real ones, so that the tests see most of the language.
var specs = []string{"../../examples/login/login.qnt", "../../examples/oauth/code_flow.qnt", "../../manual/examples/problems/problems.qnt"}

// TestEachPlace makes a mutant of each piece of code in some specs, above its line, and compares the result with the change of the tokens. A piece starts at any token, and has a few
// tokens or goes on to the end of the next line.
func TestEachPlace(t *testing.T) {
	for _, path := range specs {
		t.Run(path, func(t *testing.T) {
			t.Parallel()
			b, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			src := strings.ReplaceAll(string(b), "\r\n", "\n")
			// The mutants of the spec itself would only take time.
			src = regexp.MustCompile(`(?m)^ *//(goint:|@).*\n`).ReplaceAllString(src, "")
			f, err := syntax.Parse("m.qnt", src)
			if err != nil {
				t.Fatal(err)
			}
			tokens, _, err := syntax.Tokens(src)
			if err != nil {
				t.Fatal(err)
			}
			line := func(i int) int {
				l, _ := syntax.Pos{File: f, Offset: tokens[i].Pos}.Line()
				return l
			}
			lines := strings.SplitAfter(src, "\n")
			same, times := 0, 0
			for i := range tokens {
				if !slices.ContainsFunc(f.Modules, func(m *syntax.Module) bool { return m.Pos.Offset < tokens[i].Pos && line(i) > lineOf(m.Pos) }) {
					continue
				}
				first := i
				for first > 0 && line(first-1) == line(i) {
					first--
				}
				if first > 0 && slices.ContainsFunc(f.Modules, func(m *syntax.Module) bool { return m.Pos.Offset == tokens[first].Pos }) {
					// The comment would be before the module.
					continue
				}
				last := i
				for last+1 < len(tokens) && line(last+1) <= line(i)+1 {
					last++
				}
				for _, end := range []int{i + 1, i + 2, i + 5, last + 1} {
					if end > len(tokens) {
						continue
					}
					piece := src[tokens[i].Pos:tokens[end-1].End]
					if strings.Contains(piece, "//") {
						// It has a comment, or a string with one.
						continue
					}
					for _, change := range []string{"", "(" + piece + ")", "x_y"} {
						want := slices.Concat(textsOf(tokens[:i]), texts(t, change), textsOf(tokens[end:]))
						mutant := "//goint:mutant x\n//@breaks y\n//@- " + strings.ReplaceAll(piece, "\n", "\n//@- ") + "\n"
						mutant = strings.ReplaceAll(mutant, "//@- \n", "")
						if change != "" {
							mutant += strings.ReplaceAll("//@+ "+strings.ReplaceAll(change, "\n", "\n//@+ ")+"\n", "//@+ \n", "")
						}
						n := line(i) - 1
						ms, mistake := read(t, strings.Join(lines[:n], "")+mutant+strings.Join(lines[n:], ""))
						times++
						if mistake != "" {
							if !strings.Contains(mistake, "is no Quint") && !strings.Contains(mistake, "Write more of the code") && !strings.Contains(mistake, "changes nothing") {
								t.Fatalf("%s\nfor\n%s", mistake, mutant)
							}
							continue
						}
						if got := texts(t, ms[0].Source()); !slices.Equal(got, want) {
							t.Fatalf("another change than that of\n%s", mutant)
						}
						same++
					}
				}
			}
			if same < times/10 {
				t.Errorf("only %d of %d mutants change something, so the test shows little", same, times)
			}
		})
	}
}

func lineOf(p syntax.Pos) int {
	line, _ := p.Line()
	return line
}

func textsOf(tokens []syntax.Token) (out []string) {
	for _, t := range tokens {
		out = append(out, t.Text)
	}
	return out
}

// TestTypos makes each single mistake in the comments of some mutants. None may lose a mutant, a change or a name in silence. The result can only have another text where any text is
// right: in the name of the mutant, and after //@breaks, //@model and //@+.
func TestTypos(t *testing.T) {
	src := head + `
  //goint:mutant it goes on
  //@model m
  //@breaks small, d::large
  //@- n < 2,
  //@+ n < 3,

  //goint:mutant two lines
  //@breaks small
  //@- n + 1,
  //@- s'
  //@+ n + 2,
  //@+ s'
  action step = all { n < 2, n' = n + 1,

    //goint:mutant another string
    //@breaks small
    //@- = s
    //@+ = "a"
    s' = s }
}
`
	want, mistake := read(t, src)
	if mistake != "" {
		t.Fatal(mistake)
	}
	shape := func(ms []*Mutant) string {
		var b strings.Builder
		for _, m := range ms {
			// goint check looks for the names in //@breaks and //@model, so it finds a wrong one.
			fmt.Fprintf(&b, "breaks %v, model %v:", len(m.Breaks) > 0, m.Model != "")
			// The place is that among the tokens, since a typo in a comment moves the others.
			src := m.Pos.File.Src
			fmt.Fprintf(&b, " %d-%d %v\n", len(texts(t, src[:m.start])), len(texts(t, src[:m.end])), m.new != "")
		}
		return b.String()
	}
	var typos []string
	at := 0
	for line := range strings.SplitAfterSeq(src, "\n") {
		if text := strings.TrimLeft(line, " "); strings.HasPrefix(text, "//") {
			for i := at + len(line) - len(text); i < at+len(line); i++ {
				typos = append(typos, src[:i]+src[i+1:], src[:i]+src[i:i+1]+src[i:])
				if i+1 < at+len(line) {
					typos = append(typos, src[:i]+src[i+1:i+2]+src[i:i+1]+src[i+2:])
				}
				for _, c := range " x/@-+:,\"\n#!\u00a0" {
					typos = append(typos, src[:i]+string(c)+src[i:], src[:i]+string(c)+src[i+1:])
				}
			}
			// The line moves by one, or has the next one behind it.
			next := at + len(line) + strings.Index(src[at+len(line):], "\n") + 1
			typos = append(typos, src[:at]+src[at+len(line):next]+line+src[next:], src[:at+len(line)-1]+src[at+len(line):])
		}
		at += len(line)
	}
	found := 0
	for _, typo := range typos {
		f, err := syntax.Parse("m.qnt", typo)
		if err != nil {
			found++
			continue
		}
		ms, err := Read(f)
		if err != nil {
			found++
			continue
		}
		if got := shape(ms); got != shape(want) {
			t.Errorf("got\n%swithout an error, want\n%sfor\n%s", got, shape(want), typo)
		}
	}
	t.Logf("%d of %d typos are mistakes", found, len(typos))
	if found < len(typos)/2 {
		t.Errorf("only %d of %d typos are mistakes", found, len(typos))
	}
}
