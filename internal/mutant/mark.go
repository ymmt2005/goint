package mutant

import (
	"errors"
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/syntax"
)

// mark is a comment above an expression of an action:
//
//	//goint:refuses sold out
//	sold < SEATS,
//
//	//goint:answer d.answer
//	all { ... }
//
// For the histories, goint reads a val in its place, and nothing else has to know about comments. The names in an answer mean what they mean at this place.
type mark struct {
	syntax.Span
	kind string
	// text is the reason or the answer, and at is where it starts.
	text string
	at   int
	// of is the range of its expression.
	of struct{ start, end int }
}

const (
	refuses = "refuses"
	answer  = "answer"
)

// definition returns the text for the mark with a number. The semicolon keeps it apart from what follows, which can begin with a - or a [. An answer stays in its column, so that a mistake in it has the right place.
func (m *mark) definition(number string) string {
	if m.kind == refuses {
		return fmt.Sprintf(`val %s%s="%s";`, syntax.RefusesMark, number, m.text)
	}
	text := fmt.Sprintf("val %s%s=", syntax.AnswerMark, number)
	return text + strings.Repeat(" ", max(0, m.at-m.Pos.Offset-len(text)-1)) + "(" + m.text + ");"
}

// startMark reads a comment that is a mark.
func (r *reader) startMark(at syntax.Span, kind, text string) {
	m := &mark{Span: at, kind: kind, text: text, at: at.End - len(text)}
	if kind == refuses {
		switch m.text = strings.Join(strings.Fields(text), " "); {
		case strings.Contains(text, "//"):
			// Somebody can have joined two lines.
			r.bad(at, "the reason to refuse has no // in it")
		case strings.Contains(text, `"`):
			r.bad(at, "the reason to refuse has no \" in it")
		}
	} else if err := expression(text); err != nil {
		r.bad(at, "//goint:answer needs an expression: %v", err)
	}
	r.marks = append(r.marks, m)
}

// expression returns an error if a text is not one expression without a comment.
func expression(text string) error {
	if text == "" {
		return errors.New("there is none")
	}
	_, comments, err := syntax.Tokens("\n" + text)
	if err == nil && len(comments) > 0 {
		return errors.New("it has a comment")
	}
	if err == nil {
		_, err = syntax.ParseExpr("", text)
	}
	return short(err)
}

// short returns the first mistake without its place, for one in a text that nobody sees.
func short(err error) error {
	var one *syntax.Error
	var mistakes syntax.Errors
	switch {
	case errors.As(err, &mistakes):
		return errors.New(mistakes[0].Msg)
	case errors.As(err, &one):
		return errors.New(one.Msg)
	}
	return err
}

// withMarks returns the text of a file with definitions in place of some marks. The text has the same lines. prefix begins the number of each mark.
func withMarks(src string, marks []*mark, prefix string) string {
	var b strings.Builder
	last := 0
	for i, m := range marks {
		b.WriteString(src[last:m.Pos.Offset])
		b.WriteString(m.definition(prefix + strconv.Itoa(i+1)))
		last = m.End
	}
	return b.String() + src[last:]
}

// checkMarks finds the marks that are not in front of an expression where they mean something, and the expression of each other one.
func (r *reader) checkMarks() {
	seen := map[int]bool{}
	for _, m := range r.marks {
		f, err := syntax.Parse(r.file.Path, withMarks(r.file.Src, []*mark{m}, ""))
		var of *syntax.Expr
		if err == nil {
			of = marked(f, m.kind)
		}
		switch {
		case of == nil && m.kind == refuses:
			r.bad(m.Span, "//goint:refuses must stand above a condition in an all { ... }")
			continue
		case of == nil:
			r.bad(m.Span, "//goint:answer must stand above what an action does, such as all { ... }")
			continue
		}
		// The definition is in place of the comment, so everything after it has moved by the same distance.
		moved := len(m.definition("1")) - (m.End - m.Pos.Offset)
		next := r.tokens[slices.IndexFunc(r.tokens, func(t syntax.Token) bool { return t.Pos > m.Pos.Offset })].Pos
		if m.of.start, m.of.end = next, of.End-moved; seen[next] {
			r.bad(m.Span, "there is another comment with //goint:refuses or //goint:answer above the same code")
		}
		seen[next] = true
	}
}

// marked returns the expression of the only mark of a file, or nil if the mark has a wrong place. A reason to refuse belongs to a part of an all.
func marked(f *syntax.File, kind string) (of *syntax.Expr) {
	var walk func(e *syntax.Expr, inAll bool)
	walk = func(e *syntax.Expr, inAll bool) {
		if e == nil {
			return
		}
		if e.Kind == syntax.Let && syntax.MarkOf(e.Def.Name) != "" && !syntax.IsLoose(e.Def.Name) {
			if kind == answer || inAll {
				of = e.Body
			}
			return
		}
		if e.Def != nil {
			walk(e.Def.Expr, false)
		}
		walk(e.Body, false)
		for _, a := range e.Args {
			walk(a, e.Kind == syntax.App && e.Name == "actionAll")
		}
	}
	for _, m := range f.Modules {
		for _, d := range m.Decls {
			walk(d.Expr, false)
		}
	}
	return of
}

// Marked reports whether a spec can have a //goint:refuses or //goint:answer. Then WithMarks has something to do.
func Marked(p *resolve.Program) bool {
	return slices.ContainsFunc(p.Modules, func(m *resolve.Module) bool {
		return strings.Contains(m.Pos.File.Src, starts+refuses) || strings.Contains(m.Pos.File.Src, starts+answer)
	})
}

// WithMarks returns a function that reads files as another one does, but with a definition in place of each //goint:refuses and //goint:answer. Read and ReadAll find the mistakes in these comments. Here, a file with one stays as it is.
//
// With a mutant, it is in its file. Then a comment that no longer fits what it is above means nothing, also in another action or file. Without the mutant, it is a mistake. An answer with a mistake in itself always is.
func WithMarks(read func(path string) ([]byte, error), with *Mutant) func(path string) ([]byte, error) {
	prefix := ""
	if with != nil {
		prefix = syntax.Loose
	}
	return func(path string) ([]byte, error) {
		b, err := read(path)
		if err != nil {
			return nil, err
		}
		if with != nil && path == with.Pos.File.Path {
			// No mutant changes an import, so each file has the path of the first time.
			b = []byte(with.sourceForMarks())
		}
		f, err := syntax.Parse(path, string(b))
		if err != nil {
			return b, nil
		}
		r, err := newReader(f)
		if err != nil || len(r.errs) > 0 {
			return b, nil
		}
		return []byte(withMarks(f.Src, r.marks, prefix)), nil
	}
}
