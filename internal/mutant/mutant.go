// Package mutant reads the comments of a spec that goint acts on. Most are mutants, and mark.go has the others. A mutant is a rule of the spec with a deliberate mistake, which some property must notice:
//
//	//goint:mutant a code never locks
//	//@breaks fewGuesses
//	//@- code.wrong >= MAX_WRONG
//	//@+ code.wrong > MAX_WRONG
//	else if (code.wrong >= MAX_WRONG) { answer: Refused("locked"), code: code }
//
// A comment with goint: starts something, and one with @ belongs to it. A mistake in any of them is an error, since goint would otherwise leave out a check without a word.
package mutant

import (
	"cmp"
	"errors"
	"fmt"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/ymmt2005/goint/internal/paths"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// Mutant is a mutant in the comments of a file. Its Span is that of the comment with its name.
type Mutant struct {
	syntax.Span
	// Name says what the mutant does.
	Name string
	// Module is the module that it changes.
	Module string
	// Breaks are the invariants or temporal properties that must break, each on its own.
	Breaks []string
	// Model is the module of the model, or empty if the comment does not say it.
	Model string
	edit
}

// edit replaces the range from start to end. The new code is on one line.
type edit struct {
	start, end int
	new        string
	// around are the //goint:refuses and //goint:answer whose expressions have the code that changes. gone is the one of them that has nothing else, if there is no new code.
	around []*mark
	gone   *mark
}

// Source returns the text of the file with the mutant. All code that stays is in the same line as before, so that a mistake in it has the right one.
func (m *Mutant) Source() string { return m.source(m.Pos.File.Src[:m.start]) }

// SourceForMarks is Source for WithMarks. A //goint:refuses or //goint:answer above the code that the mutant changes is already a definition, or gone with its code.
func (m *Mutant) SourceForMarks() string {
	var before strings.Builder
	last := 0
	for i, a := range m.around {
		before.WriteString(m.Pos.File.Src[last:a.Pos.Offset])
		if a != m.gone {
			before.WriteString(a.definition(syntax.Loose + strconv.Itoa(i)))
		}
		last = a.End
	}
	return m.source(before.String() + m.Pos.File.Src[last:m.start])
}

func (m *Mutant) source(before string) string {
	src := m.Pos.File.Src
	// Without the spaces, two words could become one.
	return before + " " + m.new + " " + strings.Repeat("\n", strings.Count(src[m.start:m.end], "\n")) + src[m.end:]
}

// For reports whether a module of a program can be the model of the mutant: it uses the module that the mutant changes, and has the name that the comment says, if any.
func (m *Mutant) For(p *resolve.Program, main *resolve.Module, files *paths.Numbers) bool {
	if m.Model != "" && m.Model != main.Name {
		return false
	}
	here, err := files.Of(m.Pos.File.Path)
	return err == nil && slices.ContainsFunc(p.Uses(main), func(o *resolve.Module) bool {
		if o.Name != m.Module {
			return false
		}
		// Another directory can have a module with the same name.
		there, err := files.Of(o.Pos.File.Path)
		return err == nil && here == there
	})
}

// Missing returns the first of the properties that a module does not have, or an empty string.
func (m *Mutant) Missing(in *resolve.Module) string {
	for _, name := range m.Breaks {
		if _, ok := in.Property(name); !ok {
			return name
		}
	}
	return ""
}

// Read returns the mutants of a file that syntax.Parse has read, in the order of the file. The error is a syntax.Errors with all mistakes. It does not know whether the names of
// models and properties exist.
func Read(f *syntax.File) ([]*Mutant, error) {
	r, err := newReader(f)
	if err != nil {
		// syntax.Parse has seen all tokens, so this is a fault of goint.
		panic(err)
	}
	for _, t := range r.tokens {
		if syntax.MarkOf(t.Text) != "" {
			r.bad(syntax.Span{Pos: syntax.Pos{File: f, Offset: t.Pos}, End: t.End}, "goint uses the name %s itself. Choose another one", t.Text)
		}
	}
	if len(r.errs) == 0 {
		r.checkMarks()
	}
	mutants := r.mutants()
	if len(r.errs) > 0 {
		slices.SortStableFunc(r.errs, func(a, b *syntax.Error) int { return cmp.Compare(a.Pos.Offset, b.Pos.Offset) })
		return nil, r.errs
	}
	return mutants, nil
}

// newReader reads the comments of a file.
func newReader(f *syntax.File) (*reader, error) {
	tokens, comments, err := syntax.Tokens(f.Src)
	if err != nil {
		return nil, err
	}
	r := &reader{file: f, tokens: tokens}
	for _, c := range comments {
		r.comment(c[0], c[1])
	}
	return r, nil
}

// ReadAll returns the mutants of all files of a spec. The error is a syntax.Errors with all mistakes.
func ReadAll(p *resolve.Program) (out []*Mutant, err error) {
	var errs syntax.Errors
	seen := map[*syntax.File]bool{}
	for _, m := range p.Modules {
		f := m.Pos.File
		if seen[f] {
			continue
		}
		seen[f] = true
		ms, err := Read(f)
		var mistakes syntax.Errors
		if errors.As(err, &mistakes) {
			errs = append(errs, mistakes...)
		}
		out = append(out, ms...)
	}
	if len(errs) > 0 {
		return nil, errs
	}
	return out, nil
}

// block is a mutant as the comments have it.
type block struct {
	syntax.Span
	name, module string
	// breaks and model are nil if they are not there.
	breaks, model []string
	old, new      []string
}

type reader struct {
	file   *syntax.File
	tokens []syntax.Token
	blocks []*block
	marks  []*mark
	// open is the block that the last comment belongs to, and line is the line of that comment.
	open *block
	line int
	errs syntax.Errors
}

func (r *reader) bad(at syntax.Span, format string, args ...any) {
	r.errs = append(r.errs, &syntax.Error{Span: at, Code: "goint", Msg: fmt.Sprintf(format, args...)})
}

var (
	// other is another spelling of //goint:. Some characters before it look like a space, or like nothing.
	other = regexp.MustCompile(`(?i)^//[^\pL\pN]*goint[\s\p{Z}\p{Cf}]*:`)
	name  = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$`)
)

const (
	starts  = "//goint:"
	belongs = "//@"
)

func (r *reader) comment(start, end int) {
	text := strings.TrimRight(r.file.Src[start:end], " \t\r")
	at := syntax.Span{Pos: syntax.Pos{File: r.file, Offset: start}, End: start + len(text)}
	line, column := at.Pos.Line()
	alone := strings.TrimSpace(r.file.Src[start-column+1:start]) == ""
	b := r.open
	if line != r.line+1 || !alone {
		b = nil
	}
	r.open = nil
	switch {
	case strings.HasPrefix(text, "/*"):
		if b != nil {
			r.bad(at, "a mutant has only comments with //@ in it. Leave a line blank after the mutant")
		}
	case strings.HasPrefix(text, starts):
		if !alone {
			r.bad(at, "this comment needs a line of its own")
			return
		}
		r.open, r.line = r.start(at, text[len(starts):]), line
	case other.MatchString(text):
		r.bad(at, "write //goint: like this, with nothing between // and goint:")
	case strings.HasPrefix(text, belongs):
		word, rest := cut(text[len(belongs):])
		switch {
		case b != nil:
			r.open, r.line = b, line
			r.belong(b, at, word, rest)
		case word == "breaks" || word == "model" || strings.HasPrefix(word, "-") || strings.HasPrefix(word, "+"):
			r.bad(at, "//@%s belongs to a mutant, but the line above has none", word)
		}
	case b != nil:
		r.bad(at, "a mutant has only comments with //@ in it. Leave a line blank after the mutant")
	}
}

// cut splits a text at its first space.
func cut(text string) (word, rest string) {
	if i := strings.IndexAny(text, " \t"); i >= 0 {
		return text[:i], strings.TrimSpace(text[i:])
	}
	return text, ""
}

// start reads what comes after //goint:. It returns the block that the next lines belong to, also after a mistake, since what belongs to it is not another one.
func (r *reader) start(at syntax.Span, text string) *block {
	word, name := cut(text)
	if word == refuses || word == answer {
		r.startMark(at, word, name)
		return nil
	}
	// Nobody sees whether there are two spaces between two words.
	b := &block{Span: at, name: strings.Join(strings.Fields(name), " ")}
	switch {
	case word != "mutant":
		r.bad(at, "goint does not know //goint:%s. There are //goint:mutant, //goint:refuses and //goint:answer", word)
		return b
	case name == "":
		r.bad(at, "//goint:mutant needs the name of the mutant")
		return b
	case strings.Contains(name, "//"):
		// Somebody can have joined two lines.
		r.bad(at, "the name of a mutant has no // in it")
		return b
	}
	for _, m := range r.file.Modules {
		if m.Pos.Offset <= at.Pos.Offset && at.Pos.Offset < m.End {
			b.module = m.Name
		}
	}
	if b.module == "" {
		r.bad(at, "a mutant must be in a module")
		return b
	}
	r.blocks = append(r.blocks, b)
	return b
}

// belong reads a line with //@ in a block.
func (r *reader) belong(b *block, at syntax.Span, word, rest string) {
	switch word {
	case "breaks", "model":
		to := &b.breaks
		if word == "model" {
			to = &b.model
		}
		switch {
		case b.old != nil || b.new != nil:
			r.bad(at, "//@%s must stand before the change", word)
			return
		case *to != nil:
			r.bad(at, "the mutant has a second //@%s", word)
			return
		}
		*to = []string{}
		for n := range strings.SplitSeq(rest, ",") {
			n = strings.TrimSpace(n)
			switch {
			case !name.MatchString(n):
				r.bad(at, "//@%s needs names, and %q is none", word, n)
			case slices.Contains(*to, n):
				r.bad(at, "//@%s has %s twice", word, n)
			}
			*to = append(*to, n)
		}
		if word == "model" && len(*to) > 1 {
			r.bad(at, "a mutant has only one model")
		}
	case "-", "+":
		if rest == "" {
			r.bad(at, "there is no code after //@%s", word)
		}
		if word == "+" {
			if b.old == nil {
				r.bad(at, "//@+ needs a //@- before it, with the code that it replaces")
			}
			b.new = append(b.new, rest)
			return
		}
		if b.new != nil {
			r.bad(at, "//@- comes before //@+. A mutant changes only one place")
		}
		b.old = append(b.old, rest)
	default:
		if strings.HasPrefix(word, "-") || strings.HasPrefix(word, "+") {
			r.bad(at, "//@%s needs a space before the code", word[:1])
			return
		}
		r.bad(at, "goint does not know //@%s. A mutant can have //@breaks, //@model, //@- and //@+", word)
	}
}

// mutants makes mutants of the blocks, and finds the code that they change.
func (r *reader) mutants() (out []*Mutant) {
	if len(r.errs) > 0 {
		// The blocks are not complete, so there would be mistakes that nobody has made.
		return nil
	}
	known := map[string]*block{}
	for _, b := range r.blocks {
		if other := known[b.name]; other != nil {
			line, _ := other.Pos.Line()
			r.bad(b.Span, "the file has another mutant %q, in line %d", b.name, line)
			continue
		}
		known[b.name] = b
		if b.breaks == nil {
			r.bad(b.Span, "the mutant %q needs a //@breaks with what must notice it", b.name)
		}
		e, ok := r.edit(b)
		if !ok {
			continue
		}
		m := &Mutant{Span: b.Span, Name: b.name, Module: b.module, Breaks: b.breaks, edit: e}
		if b.model != nil {
			m.Model = b.model[0]
		}
		if _, err := syntax.Parse(m.Pos.File.Path, m.Source()); err != nil {
			var mistakes syntax.Errors
			if errors.As(err, &mistakes) {
				// The place is one in the changed text, which nobody sees.
				err = errors.New(mistakes[0].Msg)
			}
			r.bad(m.Span, "with the mutant %q, the file is no Quint: %v", m.Name, err)
		}
		out = append(out, m)
	}
	return out
}

// edit finds the code that a block changes. It is in the next line that has code.
func (r *reader) edit(b *block) (e edit, ok bool) {
	if b.old == nil {
		r.bad(b.Span, "the mutant %q needs a //@- with the code that it changes", b.name)
		return e, false
	}
	code := func(lines []string, what string) (string, []syntax.Token, bool) {
		// The line before keeps a #! from being the first one of a file, which means nothing.
		tokens, comments, err := syntax.Tokens("\n" + strings.Join(lines, "\n"))
		switch {
		case err != nil:
			var mistake *syntax.Error
			if errors.As(err, &mistake) {
				err = errors.New(mistake.Msg)
			}
			r.bad(b.Span, "the mutant %q: the code after %s: %v", b.name, what, err)
		case len(comments) > 0:
			// It could hide more than the writer of the mutant sees.
			r.bad(b.Span, "the mutant %q: the code after %s has a comment", b.name, what)
		case slices.ContainsFunc(tokens, func(t syntax.Token) bool { return strings.Contains(t.Text, "\n") }):
			r.bad(b.Span, "the mutant %q: the code after %s has a string that goes over several lines, and nobody can see the spaces and line ends in it", b.name, what)
		default:
			// Only a string could need the line ends.
			return strings.Join(lines, " "), tokens, true
		}
		return "", nil, false
	}
	_, old, okOld := code(b.old, "//@-")
	text, new, okNew := code(b.new, "//@+")
	if !okOld || !okNew {
		return e, false
	}
	same := func(a, b syntax.Token) bool { return a.Text == b.Text }
	if slices.EqualFunc(old, new, same) {
		r.bad(b.Span, "the mutant %q changes nothing", b.name)
		return e, false
	}
	first := slices.IndexFunc(r.tokens, func(t syntax.Token) bool { return t.Pos > b.Pos.Offset })
	lineOf := func(t syntax.Token) int {
		line, _ := syntax.Pos{File: r.file, Offset: t.Pos}.Line()
		return line
	}
	// There is always a token, since the } of the module comes after the comment.
	line := lineOf(r.tokens[first])
	times := 0
	for i := first; i+len(old) <= len(r.tokens) && lineOf(r.tokens[i]) == line; i++ {
		if slices.EqualFunc(r.tokens[i:i+len(old)], old, same) {
			times++
			e = edit{start: r.tokens[i].Pos, end: r.tokens[i+len(old)-1].End, new: text}
		}
	}
	switch times {
	case 0:
		r.bad(b.Span, "the mutant %q: line %d does not have the code after //@-", b.name, line)
	case 1:
		for _, m := range r.marks {
			if m.of.start > e.start || e.start >= m.of.end {
				continue
			}
			e.around = append(e.around, m)
			if len(new) == 0 && m.of.start == e.start && m.of.end <= e.end {
				// The comment would be above what comes next.
				e.gone = m
			}
		}
		return e, true
	default:
		r.bad(b.Span, "the mutant %q: line %d has the code after //@- %d times. Write more of the code around it", b.name, line, times)
	}
	return e, false
}
