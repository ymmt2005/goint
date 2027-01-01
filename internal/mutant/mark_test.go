package mutant

import (
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// markedStep has a line for each comment.
const markedStep = `  action step = {
    val m = n + 1
    //goint:answer m
    all {
      //goint:refuses  too   many
      n < 2,
      //goint:refuses
      s != "x"
        or n == 0,
      n' = m, s' = s,
    }
  }
`

// load returns the text that goint reads for histories, and the program of its module m, or the mistake in it.
func load(src string, with *Mutant) (text string, err error) {
	read := WithMarks(func(string) ([]byte, error) { return []byte(src), nil }, with)
	b, err := read("m.qnt")
	if err != nil {
		return "", err
	}
	p, err := resolve.LoadWith("m.qnt", read)
	if err != nil {
		return string(b), err
	}
	m, err := p.Main("m")
	if err != nil {
		return string(b), err
	}
	_, err = compile.Module(p, m, []string{"init", "step"}, nil)
	return string(b), err
}

func TestMarks(t *testing.T) {
	src := head + markedStep + tail
	if _, err := read(t, src); err != "" {
		t.Fatal(err)
	}
	got, err := load(src, nil)
	if err != nil {
		t.Fatal(err)
	}
	want := strings.NewReplacer(`//goint:answer m`, `val goint_a1= (m);`, `//goint:refuses  too   many`, `val goint_r2="too many";`, "//goint:refuses\n", "val goint_r3=\"\";\n").Replace(src)
	if got != want {
		t.Errorf("got\n%s\nwant\n%s", got, want)
	}
	if got, err := load(strings.ReplaceAll(src, "\n", "\r\n"), nil); err != nil || got != strings.ReplaceAll(want, "\n", "\r\n") {
		t.Errorf("with \\r\\n: %v\n%q", err, got)
	}
}

// TestMarkMistakes has mistakes that every command finds.
func TestMarkMistakes(t *testing.T) {
	const alone = "//goint:refuses must stand above a condition in an all"
	for _, c := range []struct{ body, want string }{
		{"  //goint:refuses\n" + step, "m.qnt:5:3: [goint] " + alone},
		{"  action step = all {\n n < 2, n' = n + 1, s' = s\n //goint:refuses\n }\n", alone},
		{"  action step = all { n' = n + 1, s' = s, n < \n//goint:refuses\n 2 }\n", alone},
		{"  action step = all { n' = n + 1, s' = s, and {\n//goint:refuses\n n < 2 } }\n", alone},
		{"  action step = all { n' = n + 1, s' = s, if (n < 2)\n//goint:refuses\n n < 2 else false }\n", alone},
		{"  action step = any {\n//goint:refuses\n n < 2, all { n' = n + 1, s' = s } }\n", alone},
		{"  val a =\n//goint:refuses\n n < 2\n" + step, alone},
		{"  action step = all { //goint:refuses\n n < 2, n' = n + 1, s' = s }\n", "a line of its own"},
		{"  action step = all {\n// goint:refuses\n n < 2, n' = n + 1, s' = s }\n", "write //goint: like this"},
		{"  action step = all {\n//goint:refuse\n n < 2, n' = n + 1, s' = s }\n", "goint does not know //goint:refuse. There are"},
		{"  action step = all {\n//goint:refuses the \"n\"\n n < 2, n' = n + 1, s' = s }\n", `has no " in it`},
		{"  action step = all {\n//goint:refuses a //goint:refuses b\n n < 2, n' = n + 1, s' = s }\n", "has no // in it"},
		{"  action step = all {\n//goint:refuses a\n//goint:refuses b\n n < 2, n' = n + 1, s' = s }\n", "m.qnt:7:1: [goint] there is another comment"},
		{"  action step =\n//goint:answer n\n//goint:answer s\n all { n < 2, n' = n + 1, s' = s }\n", "m.qnt:7:1: [goint] there is another comment"},
		{"  //goint:answer n\n" + step, "//goint:answer must stand above what an action does"},
		{"  action step =\n//goint:answer\n all { n < 2, n' = n + 1, s' = s }\n", "//goint:answer needs an expression: there is none"},
		{"  action step =\n//goint:answer n +\n all { n < 2, n' = n + 1, s' = s }\n", "//goint:answer needs an expression: "},
		{"  action step =\n//goint:answer n) + (n\n all { n < 2, n' = n + 1, s' = s }\n", "//goint:answer needs an expression: "},
		{"  action step =\n//goint:answer n // why\n all { n < 2, n' = n + 1, s' = s }\n", "it has a comment"},
		{"  action step =\n//goint:answer n /* why */\n all { n < 2, n' = n + 1, s' = s }\n", "it has a comment"},
		{"  action step =\n//goint:answer #! n\n all { n < 2, n' = n + 1, s' = s }\n", "//goint:answer needs an expression: "},
		{"  action step =\n//goint:answer \"a\n all { n < 2, n' = n + 1, s' = s }\n", "//goint:answer needs an expression: "},
		{"  val goint_r1 = 1\n" + step, "goint uses the name goint_r1 itself"},
		{"  val goint_a23 = 1\n" + step, "goint uses the name goint_a23 itself"},
	} {
		if _, err := read(t, head+c.body+tail); !strings.Contains(err, c.want) {
			t.Errorf("%sgot %q, want %q", c.body, err, c.want)
		}
	}
	if _, err := read(t, head+"  val goint_refuses = 1\n  val goint_a = 1\n  val goint_a1b = 1\n"+step+tail); err != "" {
		t.Errorf("other names: %s", err)
	}
}

// TestMarkTypes has mistakes that show only when goint reads the comments for histories. The place is that in the comment.
func TestMarkTypes(t *testing.T) {
	for _, c := range []struct{ body, want string }{
		{"  action step = all {\n//goint:refuses\n n < 2, \n//goint:refuses\n n' = n + 1, s' = s }\n", "m.qnt:9:2: [goint] //goint:refuses must stand above a condition, but this does something"},
		// Below another mistake, this is not one more.
		{"  action bad = all { n' = 1, n' = 2 }\n  action step =\n//goint:answer n\n bad\n", "m.qnt:5:16: [QNT202]"},
		{"  action step =\n//goint:answer unknown\n all { n < 2, n' = n + 1, s' = s }\n", "m.qnt:6:16:"},
		{"  action step =\n//goint:answer n + s\n all { n < 2, n' = n + 1, s' = s }\n", "m.qnt:6:"},
		{"  action step =\n//goint:answer n' = 1\n all { n < 2, n' = n + 1, s' = s }\n", "m.qnt:6:"},
		{"  action step = all {\n//goint:answer n\n n < 2, n' = n + 1, s' = s }\n", "m.qnt:6:16: [goint] //goint:answer must stand above what an action does, but this only has conditions"},
	} {
		src := head + c.body + tail
		if _, err := read(t, src); err != "" {
			t.Errorf("%s%s", c.body, err)
		}
		if _, err := load(src, nil); err == nil || !strings.Contains(err.Error(), c.want) || strings.Count(err.Error(), "\n") > 0 {
			t.Errorf("%sgot %v, want only %q", c.body, err, c.want)
		}
	}
}

// TestMutantsWithMarks makes many mutants of a step with comments. Without the comments, some of them are specs. Then they must also be specs with them, and a comment must go with its condition.
func TestMutantsWithMarks(t *testing.T) {
	src := head + markedStep + tail
	tokens, _, err := syntax.Tokens(src)
	if err != nil {
		t.Fatal(err)
	}
	f, err := syntax.Parse("m.qnt", src)
	if err != nil {
		t.Fatal(err)
	}
	line := func(i int) int {
		l, _ := syntax.Pos{File: f, Offset: tokens[i].Pos}.Line()
		return l
	}
	lines := strings.SplitAfter(src, "\n")
	good := 0
	for i := range tokens {
		if line(i) < 5 {
			continue
		}
		for end := i + 1; end < len(tokens) && end < i+14; end++ {
			piece := src[tokens[i].Pos:tokens[end-1].End]
			var code []string
			for l := range strings.Lines(piece) {
				if l = strings.TrimSpace(l); !strings.HasPrefix(l, "//") {
					code = append(code, "//@- "+l+"\n")
				}
			}
			for _, change := range []string{"", "true", "true,", "n < 5", "n' = 0,", "' = 2", "' = 2,", "n < 5, n' = 0", "all { n' = 0, s' = s }", "}", "} }"} {
				mutant := "//goint:mutant x\n//@breaks y\n" + strings.Join(code, "")
				if change != "" {
					mutant += "//@+ " + change + "\n"
				}
				n := line(i) - 1
				ms, mistake := read(t, strings.Join(lines[:n], "")+mutant+strings.Join(lines[n:], ""))
				if mistake != "" {
					continue
				}
				// This one has no comments at all.
				var plain strings.Builder
				for l := range strings.Lines(ms[0].Source()) {
					if !strings.HasPrefix(strings.TrimSpace(l), "//") {
						plain.WriteString(l)
					}
				}
				if _, err := load(plain.String(), nil); err != nil {
					continue
				}
				text, err := load(ms[0].Source(), ms[0])
				good++
				if err != nil {
					t.Errorf("%v\n%s\ngives\n%s", err, mutant, text)
				}
				// The reason for a condition cannot belong to another one.
				if strings.Contains(text, `"too many"`) && strings.Contains(ms[0].Pos.File.Src[ms[0].start:ms[0].end], "n < 2,") && change == "" {
					t.Errorf("the reason is still there with\n%s\n%s", mutant, text)
				}
			}
		}
	}
	if good < 50 {
		t.Errorf("only %d mutants are specs", good)
	}
}
