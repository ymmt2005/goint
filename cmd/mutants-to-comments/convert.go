package main

import (
	"cmp"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/paths"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/suite"
	"github.com/ymmt2005/goint/internal/syntax"
)

// result is what happened to the mutants of a list.
type result struct {
	path      string
	converted int
	// left says why a mutant has no comment.
	left []error
}

// spec is a file with modules.
type spec struct {
	path string
	// text is what the file had at first, with the line ends of Unix, as goint compares it with a list. source is the same with its own line ends, and changed has the comments, too.
	text, source, changed string
}

// files has each spec once, since two directories can have the same one through a link.
type files struct {
	paths.Numbers
	specs map[int]*spec
}

func (fs *files) read(path string) (*spec, *syntax.File, error) {
	f, err := syntax.ParseFile(path)
	if err != nil {
		return nil, nil, err
	}
	n, err := fs.Of(path)
	if err != nil {
		return nil, nil, err
	}
	s := fs.specs[n]
	if s == nil {
		s = &spec{path: f.Path, text: unix(f.Src), source: f.Src, changed: f.Src}
		if fs.specs == nil {
			fs.specs = map[int]*spec{}
		}
		fs.specs[n] = s
	}
	return s, f, nil
}

func unix(text string) string { return strings.ReplaceAll(text, "\r\n", "\n") }

// directory has the specs next to some lists.
type directory struct {
	*files
	path string
	// here has the specs by the names of their files, and home the name of the file of each module.
	here map[string]*spec
	home map[string]string
	// lists are those of the command.
	lists []listed
	// models are those of all lists that must hold, and modules has their names.
	models  []*resolve.Program
	modules []string
}

type listed struct {
	path string
	*suite.Suite
}

func readDirectory(path string, fs *files) (*directory, error) {
	d := &directory{files: fs, path: path, here: map[string]*spec{}, home: map[string]string{}}
	entries, err := os.ReadDir(path)
	if err != nil {
		return nil, err
	}
	for _, e := range entries {
		// These are the files that goint check looks at.
		if e.IsDir() || filepath.Ext(e.Name()) != ".qnt" || strings.HasPrefix(e.Name(), ".") {
			continue
		}
		s, f, err := fs.read(filepath.Join(path, e.Name()))
		if err != nil {
			return nil, err
		}
		if _, err := mutant.Read(f); err != nil {
			return nil, err
		}
		d.here[e.Name()] = s
		for _, m := range f.Modules {
			if other := d.home[m.Name]; other != "" {
				return nil, fmt.Errorf("%s and %s both have the module %s", filepath.Join(path, other), f.Path, m.Name)
			}
			d.home[m.Name] = e.Name()
		}
	}
	return d, nil
}

// add reads a list of the directory.
func (d *directory) add(path string) error {
	s, err := suite.Read(path)
	if err != nil {
		return err
	}
	for _, m := range s.Models {
		home := d.home[m.Module]
		if home == "" {
			return fmt.Errorf("%s: no .qnt file in %s has the module %s", path, d.path, m.Module)
		}
		if !m.Holds() || slices.Contains(d.modules, m.Module) {
			continue
		}
		// The spec can be known by a path in another directory, where its imports have another meaning.
		p, err := resolve.Load(filepath.Join(d.path, home))
		if err != nil {
			return err
		}
		d.models, d.modules = append(d.models, p), append(d.modules, m.Module)
	}
	d.lists = append(d.lists, listed{path, s})
	return nil
}

// convert finds the comments for a list. It writes nothing.
func (d *directory) convert(l listed) *result {
	r := &result{path: l.path}
	for _, m := range l.Models {
		other := d.otherwise(m)
		for _, mu := range m.Mutants {
			var err error
			if other != "" {
				err = fmt.Errorf("%s has the module with another init or step, and a comment could mean that one. Give one of them a module of its own", other)
			} else {
				err = d.move(m, mu)
			}
			if err != nil {
				r.left = append(r.left, fmt.Errorf("the mutant %q of the model %s: %w", mu.Name, m.Module, err))
				continue
			}
			r.converted++
		}
	}
	return r
}

// otherwise returns the list whose first model with the same module has another init or step, or an empty string. goint check takes the first one for the comments.
func (d *directory) otherwise(m suite.Model) string {
	for _, l := range d.lists {
		i := slices.IndexFunc(l.Models, func(o suite.Model) bool { return o.Holds() && o.Module == m.Module })
		if i >= 0 && (l.Models[i].Init != m.Init || l.Models[i].Step != m.Step) {
			return l.path
		}
	}
	return ""
}

// move puts a mutant of a model into comments. If it cannot, it changes nothing.
func (d *directory) move(m suite.Model, mu suite.Mutant) error {
	if len(mu.Changes) > 1 {
		return errors.New("it has several changes, and a comment makes only one. Make it one change of several lines, or a variant of the model")
	}
	change := mu.Changes[0]
	name := d.home[m.Module]
	in := cmp.Or(change.In, name)
	f := d.here[in]
	if f == nil {
		return fmt.Errorf("there is no %s", in)
	}
	texts, err := mu.Apply(name, func(name string) (string, error) { return d.here[name].text, nil })
	if err != nil {
		return err
	}
	want := texts[in]
	// A comment has no line ends and no spaces around the name.
	mu.Name = strings.Join(strings.Fields(mu.Name), " ")
	var breaks []string
	for _, b := range mu.Breaks {
		if !slices.Contains(breaks, b) {
			breaks = append(breaks, b)
		}
	}
	mu.Breaks = breaks
	// Another model can have the same mutant.
	if ok, err := d.fits(f.path, f.changed, m.Module, mu, want); ok && err == nil {
		return nil
	}
	var first error
	// goint needs the name of the model only if it could take several, and a comma at the end only if the code would be there twice without it.
	for _, try := range []struct{ named, comma bool }{{false, false}, {true, false}, {false, true}, {true, true}} {
		text, err := insert(f, m.Module, mu, try.named, try.comma)
		if err == nil {
			var ok bool
			if ok, err = d.fits(f.path, text, m.Module, mu, want); ok && err == nil {
				f.changed = text
				return nil
			}
		}
		if err != nil && first == nil {
			first = err
		}
	}
	if first == nil {
		first = fmt.Errorf("goint would not check it with the model %s", m.Module)
	}
	return first
}

// insert returns the text of a spec with one more mutant, with a line for its model if named is true. comma says that a comma at the end stays, also if the old and the new code have it.
func insert(f *spec, model string, mu suite.Mutant, named, comma bool) (string, error) {
	b, token, err := block(f.text, mu.Changes[0], comma)
	if err != nil {
		return "", err
	}
	head := []string{"//goint:mutant " + mu.Name}
	if named {
		head = append(head, "//@model "+model)
	}
	head = append(head, "//@breaks "+strings.Join(mu.Breaks, ", "))
	return above(f.changed, token, append(head, b...))
}

// fits reports whether the text of a spec has a mutant that goint checks with a model, and with no other one. want is the text of the file with the change.
func (d *directory) fits(path, text, model string, mu suite.Mutant, want string) (bool, error) {
	file, err := syntax.Parse(path, text)
	if err != nil {
		return false, err
	}
	ms, err := mutant.Read(file)
	if err != nil {
		var mistakes syntax.Errors
		if errors.As(err, &mistakes) {
			// The places are those in a text that nobody sees, and the first mistake can lead to others.
			err = errors.New(inLine.ReplaceAllStringFunc(mistakes[0].Msg, func(s string) string {
				if strings.HasPrefix(s, ",") {
					return ""
				}
				return "the spec"
			}))
		}
		return false, err
	}
	i := slices.IndexFunc(ms, func(m *mutant.Mutant) bool { return m.Name == mu.Name })
	if i < 0 {
		return false, errors.New("there is no place for a comment above the code")
	}
	m := ms[i]
	// For the list, goint gives the whole file the line ends of Unix, also within a string. With a comment, all but the change stays as it is.
	if same, err := sameCode(unix(m.Source()), want); err != nil || !same {
		return false, errors.Join(err, errors.New("the comments would not change the same code"))
	}
	if !slices.Equal(slices.Sorted(slices.Values(m.Breaks)), slices.Sorted(slices.Values(mu.Breaks))) {
		return false, errors.New("the spec has a mutant with this name that breaks something else")
	}
	var fitting []string
	for k, p := range d.models {
		main, err := p.Main(d.modules[k])
		if err != nil {
			return false, err
		}
		if m.For(p, main, &d.Numbers) && m.Missing(main) == "" {
			fitting = append(fitting, d.modules[k])
		}
	}
	return slices.Equal(fitting, []string{model}), nil
}

// inLine is a place in a message.
var inLine = regexp.MustCompile(`, in line \d+|\bline \d+`)

// sameCode reports whether two sources differ only in spaces and comments.
func sameCode(a, b string) (bool, error) {
	x, _, err := syntax.Tokens(a)
	if err != nil {
		return false, err
	}
	y, _, err := syntax.Tokens(b)
	return slices.EqualFunc(x, y, func(a, b syntax.Token) bool { return a.Text == b.Text }), err
}

// block returns the lines with the old and the new code of a change whose old code is there once, and the number of the first token that it changes.
func block(text string, c suite.Change, comma bool) (lines []string, token int, err error) {
	at, end, _ := suite.Find(text, c.Old)
	tokens, _, err := syntax.Tokens(text)
	if err != nil {
		return nil, 0, err
	}
	// The text can begin or end within a word, but a comment has only whole ones.
	first := slices.IndexFunc(tokens, func(t syntax.Token) bool { return t.End > at })
	last := first
	for last < len(tokens) && last >= 0 && tokens[last].Pos < end {
		last++
	}
	if first == last {
		return nil, 0, fmt.Errorf("there is no code in %q", c.Old)
	}
	from, to := min(at, tokens[first].Pos), max(end, tokens[last-1].End)
	old, err := codeOf(text[from:to])
	if err != nil {
		return nil, 0, err
	}
	changed, err := codeOf(text[from:at] + *c.New + text[end:to])
	if err != nil {
		return nil, 0, err
	}
	if o, ok := strings.CutSuffix(old, ","); ok && o != "" && !comma {
		if n, ok := strings.CutSuffix(changed, ","); ok && n != "" {
			// It is the end of an element in both.
			old, changed = strings.TrimSpace(o), strings.TrimSpace(n)
		}
	}
	add := func(word, code string) {
		for l := range strings.SplitSeq(code, "\n") {
			lines = append(lines, word+" "+l)
		}
	}
	add("//@-", old)
	if changed != "" {
		add("//@+", changed)
	}
	return lines, first, nil
}

// codeOf returns a code without comments and empty lines, and without the spaces that all lines but the first begin with.
func codeOf(text string) (string, error) {
	_, comments, err := syntax.Tokens(text)
	if err != nil {
		return "", err
	}
	for _, c := range slices.Backward(comments) {
		text = text[:c[0]] + " " + text[c[1]:]
	}
	var lines []string
	indent := -1
	for l := range strings.SplitSeq(strings.TrimSpace(text), "\n") {
		l = strings.TrimRight(l, " \t")
		n := len(l) - len(strings.TrimLeft(l, " \t"))
		if len(lines) > 0 && l != "" && (indent < 0 || n < indent) {
			indent = n
		}
		if l != "" {
			lines = append(lines, l)
		}
	}
	for i := 1; i < len(lines); i++ {
		lines[i] = lines[i][indent:]
	}
	return strings.Join(lines, "\n"), nil
}

// above puts comments above the line with a token, with an empty line before them unless a { is there. If there are other comments, these stay next to the code.
func above(text string, token int, comments []string) (string, error) {
	tokens, others, err := syntax.Tokens(text)
	if err != nil {
		return "", err
	}
	lineStart := func(at int) int { return strings.LastIndexByte(text[:at], '\n') + 1 }
	code := lineStart(tokens[token].Pos)
	line, _, _ := strings.Cut(text[code:], "\n")
	end := "\n"
	if strings.HasSuffix(line, "\r") {
		end = "\r\n"
	}
	indent := line[:len(line)-len(strings.TrimLeft(line, " \t"))]
	at := code
	for _, c := range slices.Backward(others) {
		start := lineStart(c[0])
		// One in the same line as other code does not belong to the next line.
		if c[0] < at && strings.TrimSpace(text[start:c[0]]) == "" && (c[1] > at || strings.TrimSpace(text[c[1]:at]) == "" && strings.Count(text[c[1]:at], "\n") <= 1) {
			at = start
		}
	}
	if strings.HasPrefix(strings.TrimSpace(text[at:]), "//goint:") {
		// The other mutants of this code come first.
		at = code
	}
	var b strings.Builder
	b.WriteString(text[:at])
	before := text[:at]
	if i := strings.LastIndexByte(strings.TrimSuffix(before, "\n"), '\n'); i >= 0 {
		before = before[i:]
	}
	if before = strings.TrimSpace(before); before != "" && !strings.HasSuffix(before, "{") {
		b.WriteString(end)
	}
	for _, c := range comments {
		b.WriteString(indent + c + end)
	}
	if at < code {
		b.WriteString(end)
	}
	return b.String() + text[at:], nil
}
