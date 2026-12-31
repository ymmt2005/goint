// Package suite reads a goint.yaml, which lists what must come out of the checks of a directory with specs.
package suite

import (
	"bytes"
	"cmp"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/goccy/go-yaml"

	"github.com/ymmt2005/goint/internal/syntax"
)

// Suite is the content of the file.
type Suite struct {
	Models []Model `yaml:"models"`
	// Testdata says which data the specs give to tests.
	Testdata []Data `yaml:"testdata"`
}

// Data is a file with data that a module gives to a test.
type Data struct {
	Module string `yaml:"module"`
	// Histories asks for histories in place of cases.
	Histories bool `yaml:"histories"`
	// MaxSteps is how many steps all histories together can have. It is 0 if the key is not there.
	MaxSteps int `yaml:"maxSteps"`
	// MaxStates is how many states a model can have before its histories are random runs. It is 0 if the key is not there.
	MaxStates int `yaml:"maxStates"`
	// Out is the path of the file from the root of the repository, with slashes.
	Out string `yaml:"out"`
	// Program is not supported. Another tool has this key, to run a program that makes another file of the data. It is nil if the key is not there.
	Program *string `yaml:"program"`
}

// Names is a list of names. In the file, it can also be a single one.
type Names []string

// UnmarshalYAML implements yaml.InterfaceUnmarshaler.
func (n *Names) UnmarshalYAML(decode func(any) error) error {
	var one string
	if decode(&one) == nil {
		*n = Names{one}
		return nil
	}
	return decode((*[]string)(n))
}

// empty reports whether the key is there, but a name is not.
func (n Names) empty() bool { return n != nil && len(n) == 0 || slices.Contains(n, "") }

// Model is what must come out of the checks of a module. Without Breaks and Keeps, all its invariants must hold, and some
// state must reach each of its observations. Breaks and Keeps can have temporal properties, too.
type Model struct {
	Module string `yaml:"module"`
	// Init and Step are the actions. Read sets them to init and step if they are not there.
	Init string `yaml:"init"`
	Step string `yaml:"step"`
	// Temporal are the temporal properties that must hold, too. Many definitions with this name are only assumptions, so goint checks no others.
	Temporal Names `yaml:"temporal"`
	// Breaks are invariants that must each be false in some state, or temporal properties that must be false.
	Breaks Names `yaml:"breaks"`
	// Keeps are invariants that must be true in every state, or temporal properties that must hold.
	Keeps Names `yaml:"keeps"`
	// Mutants belong to a model that must hold.
	Mutants []Mutant `yaml:"mutants"`
}

// Holds reports whether everything in the model must hold.
func (m Model) Holds() bool { return len(m.Breaks) == 0 && len(m.Keeps) == 0 }

// Mutant is a change of a model that must break each of some invariants. If it does not, the model does not check the changed
// rule at all.
type Mutant struct {
	// Name says what the mutant does.
	Name   string `yaml:"name"`
	Breaks Names  `yaml:"breaks"`
	// Change is for a mutant with a single one. Read moves it to Changes.
	Change  `yaml:",inline"`
	Changes []Change `yaml:"changes"`
}

// Change replaces a text that occurs once in a file.
type Change struct {
	// In is the name of the file, in the directory of the suite. If it is empty, it is the file with the module.
	In  string `yaml:"in"`
	Old string `yaml:"old"`
	// New is empty to delete the text. It is nil only in a wrong file.
	New *string `yaml:"new"`
}

// Read reads a file.
func Read(name string) (*Suite, error) {
	b, err := os.ReadFile(name)
	if err != nil {
		return nil, err
	}
	s, err := parse(b)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", name, err)
	}
	return s, nil
}

func parse(b []byte) (*Suite, error) {
	// Programs on Windows can write both. The YAML package refuses the mark, and does not join quoted lines as it should if
	// they have these ends.
	b = bytes.TrimPrefix(b, []byte("\ufeff"))
	b = bytes.ReplaceAll(b, []byte("\r\n"), []byte("\n"))
	s := &Suite{}
	d := yaml.NewDecoder(bytes.NewReader(b), yaml.Strict())
	if err := d.Decode(s); err != nil && err != io.EOF {
		return nil, err
	}
	if err := d.Decode(&Suite{}); err != io.EOF {
		return nil, errors.New("there is a second document after ---")
	}
	// A key without a value looks as if it was not there, and a number or a truth value could turn into another text, as 0x10
	// into 16. Both could change what a check means. This looks at the whole file, so no key can be forgotten.
	var plain any
	if err := yaml.Unmarshal(b, &plain); err != nil {
		return nil, err
	}
	if plain != nil {
		if err := onlyText("", plain); err != nil {
			return nil, err
		}
	}
	for i := range s.Models {
		m := &s.Models[i]
		m.Init, m.Step = cmp.Or(m.Init, "init"), cmp.Or(m.Step, "step")
	}
	return s, s.validate()
}

// truths are the keys that have a truth value.
var truths = []string{"histories"}

// numbers are the keys that have a number.
var numbers = []string{"maxSteps", "maxStates"}

// onlyText checks that there is nothing but texts in lists and mappings, except for the truths and the numbers. at is the path of v.
func onlyText(at string, v any) error {
	switch v := v.(type) {
	case string:
		return nil
	case map[string]any:
		for _, k := range slices.Sorted(maps.Keys(v)) {
			at := strings.TrimPrefix(at+"."+k, ".")
			if slices.Contains(truths, k) {
				if _, ok := v[k].(bool); !ok {
					return fmt.Errorf("%s must be true or false", at)
				}
				continue
			}
			if slices.Contains(numbers, k) {
				if n, ok := v[k].(uint64); !ok || n == 0 {
					return fmt.Errorf("%s must be a whole number greater than 0", at)
				}
				continue
			}
			if err := onlyText(at, v[k]); err != nil {
				return err
			}
		}
		return nil
	case []any:
		for i, e := range v {
			if err := onlyText(fmt.Sprintf("%s[%d]", at, i), e); err != nil {
				return err
			}
		}
		return nil
	case nil:
		return fmt.Errorf("%s has no value. '' is an empty text", at)
	}
	return fmt.Errorf("%s is no text. It needs quotes", at)
}

// changes moves a single change into the list.
func (m *Mutant) changes() error {
	single := m.Change != Change{}
	switch {
	case single && m.Changes != nil:
		return errors.New("has changes, and also a change of its own")
	case single:
		m.Changes = []Change{m.Change}
		m.Change = Change{}
	case len(m.Changes) == 0:
		return errors.New("has no old and new text")
	}
	return nil
}

func (s *Suite) validate() error {
	var errs []error
	bad := func(format string, args ...any) { errs = append(errs, fmt.Errorf(format, args...)) }
	switch {
	case s.Models == nil && s.Testdata == nil:
		bad("there are no models and no testdata")
	case s.Models != nil && len(s.Models) == 0:
		bad("there are no models")
	case s.Testdata != nil && len(s.Testdata) == 0:
		bad("there is no testdata")
	}
	modules := map[[3]string]bool{}
	for i, m := range s.Models {
		at := "the model " + m.Module
		key := [3]string{m.Module, m.Init, m.Step}
		switch {
		case m.Module == "":
			at = fmt.Sprintf("models[%d]", i)
			bad("%s has no module", at)
		case modules[key]:
			bad("%s is there twice with the same init and step", at)
		}
		modules[key] = true
		if m.Breaks.empty() || m.Keeps.empty() || m.Temporal.empty() {
			bad("%s: breaks, keeps or temporal has no name in it", at)
		}
		if m.Temporal != nil && !m.Holds() {
			bad("%s has temporal, but also breaks or keeps, which can name temporal properties themselves", at)
		}
		if len(m.Mutants) > 0 && !m.Holds() {
			bad("%s has mutants, but also breaks or keeps. A mutant proves something only if everything holds without it", at)
		}
		mutants := map[string]bool{}
		for i := range m.Mutants {
			mu := &m.Mutants[i]
			at := fmt.Sprintf("the model %s: the mutant %q", m.Module, mu.Name)
			switch {
			case mu.Name == "":
				at = fmt.Sprintf("the model %s: mutants[%d]", m.Module, i)
				bad("%s has no name", at)
			case mutants[mu.Name]:
				bad("%s is there twice", at)
			}
			mutants[mu.Name] = true
			if mu.Breaks == nil || mu.Breaks.empty() {
				bad("%s has to name what it breaks", at)
			}
			if err := mu.changes(); err != nil {
				bad("%s %w", at, err)
			}
			for i, c := range mu.Changes {
				at := at
				if len(mu.Changes) > 1 {
					at = fmt.Sprintf("%s: changes[%d]", at, i)
				}
				if c.In != "" && (filepath.Base(c.In) != c.In || filepath.Ext(c.In) != ".qnt") {
					bad("%s: %q is no .qnt file in this directory", at, c.In)
				}
				switch {
				case c.Old == "" || c.New == nil:
					bad("%s needs old and new. new: '' deletes the text", at)
				case c.Old == *c.New:
					bad("%s changes nothing", at)
				}
			}
		}
	}
	outs := map[string]bool{}
	for i, d := range s.Testdata {
		at := "the testdata of " + d.Module
		if d.Module == "" {
			at = fmt.Sprintf("testdata[%d]", i)
			bad("%s has no module", at)
		}
		if d.MaxSteps != 0 && !d.Histories {
			bad("%s has maxSteps, which is only for histories", at)
		}
		if d.MaxStates != 0 && !d.Histories {
			bad("%s has maxStates, which is only for histories", at)
		}
		switch {
		case d.Out == "":
			bad("%s has no out, which is the file to write", at)
		case !portable.MatchString(d.Out):
			bad("%s: %q is no path of a .json file from the root of the repository. Between the slashes, a name has only the characters A-Z a-z 0-9 . _ - and does not end in a dot", at, d.Out)
		case device.MatchString(d.Out):
			bad("%s: Windows cannot have a file %q", at, d.Out)
		case outs[strings.ToLower(d.Out)]:
			// Windows and macOS have one file for two names that differ only in the case of letters.
			bad("%s: another one writes %s, too", at, d.Out)
		}
		outs[strings.ToLower(d.Out)] = true
	}
	return errors.Join(errs...)
}

// portable is a path with slashes to a .json file that every system can have. The letters are those that each system treats alike.
var portable = regexp.MustCompile(`^([A-Za-z0-9._-]*[A-Za-z0-9_-]/)*[A-Za-z0-9._-]+\.json$`)

// device is a path with a name that stands for a device on Windows, also with an extension: https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file
var device = regexp.MustCompile(`(?i)(^|/)(con|prn|aux|nul|com[1-9]|lpt[1-9])([./]|$)`)

// Find returns the first place of a text in a spec, from its start to its end, and how often the text is there. Mutants in comments do not count, since they repeat the code that they change. One can
// also stand between two lines of the text. Blank lines around it can belong to it, so there, the number of blank lines does not matter.
func Find(spec, text string) (from, to, times int) {
	code := without(spec)
	for i := 0; i < len(code); {
		n := code[i:].starts(text)
		if n == 0 {
			i++
			continue
		}
		if times++; times == 1 {
			from, to = code[i].at, code[i+n-1].at+1
		}
		i += n
	}
	return from, to, times
}

// ofMutant is a line of a mutant. Other tools also use comments with //@.
var ofMutant = regexp.MustCompile(`^//(goint:|@[-+]|@(breaks|model)([ \t]|$))`)

// letter is a byte of a spec.
type letter struct {
	byte
	// at is its place in the spec.
	at int
	// after is true at the start of the line after a mutant and the blank lines around it.
	after bool
}

type letters []letter

// without returns a spec without its mutants in comments.
func without(spec string) (out letters) {
	_, comments, _ := syntax.Tokens(spec)
	comments = slices.DeleteFunc(comments, func(c [2]int) bool { return !ofMutant.MatchString(spec[c[0]:c[1]]) })
	// ended is where the last line with code ends in out.
	at, ended, after := 0, 0, false
	for line := range strings.Lines(spec) {
		start, code := at, line
		at += len(line)
		mutant := len(comments) > 0 && comments[0][0] < at
		if mutant {
			code, comments = line[:comments[0][0]-start], comments[1:]
		}
		isBlank := strings.TrimSpace(code) == ""
		if isBlank && mutant {
			// The blank lines before it go, too.
			out, after = out[:ended], true
		}
		if isBlank && after {
			continue
		}
		for i := range len(code) {
			out = append(out, letter{code[i], start + i, after && i == 0})
		}
		if mutant && strings.HasSuffix(line, "\n") {
			out = append(out, letter{'\n', at - 1, false})
		}
		if after = false; !isBlank {
			ended = len(out)
		}
	}
	return out
}

// starts returns how many letters at the start are a text, or 0 if it is not there.
func (ls letters) starts(text string) int {
	for i, l := range ls {
		if l.after && i > 0 {
			text = blankLines.ReplaceAllString(text, "")
		}
		if text == "" {
			return i
		}
		if text[0] != l.byte {
			return 0
		}
		text = text[1:]
	}
	if text == "" {
		return len(ls)
	}
	return 0
}

// blankLines are those that a text begins with.
var blankLines = regexp.MustCompile(`^([ \t]*\n)+`)

// Apply returns the files that the mutant changes, by name, with their new text. file is the one with the module, and read
// returns the text of a file.
func (m Mutant) Apply(file string, read func(name string) (string, error)) (map[string]string, error) {
	out, comments := map[string]string{}, map[string][]string{}
	var errs []error
	for _, c := range m.Changes {
		in := cmp.Or(c.In, file)
		text, ok := out[in]
		if !ok {
			var err error
			if text, err = read(in); err != nil {
				return nil, err
			}
			// The list has no line ends of Windows either.
			text = strings.ReplaceAll(text, "\r\n", "\n")
			out[in], comments[in] = text, syntax.Comments(text)
		}
		from, to, n := Find(text, c.Old)
		if n != 1 {
			errs = append(errs, fmt.Errorf("%q occurs %d times in %s, want 1", c.Old, n, in))
			continue
		}
		out[in] = text[:from] + *c.New + text[to:]
	}
	for _, name := range slices.Sorted(maps.Keys(out)) {
		for _, comment := range syntax.Comments(out[name]) {
			// It could hide more than the writer of the mutant sees, and that could be why an invariant breaks. Each comment counts
			// once, since a new one can have the text of an old one.
			if i := slices.Index(comments[name], comment); i >= 0 {
				comments[name] = slices.Delete(comments[name], i, i+1)
				continue
			}
			errs = append(errs, fmt.Errorf("the change makes a new comment in %s, %q. A mutant cannot have one, but goint.yaml can, with #", name, comment))
		}
	}
	return out, errors.Join(errs...)
}
