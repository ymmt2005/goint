package main

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/ymmt2005/goint/internal/mutant"
	"github.com/ymmt2005/goint/internal/paths"
	"github.com/ymmt2005/goint/internal/report"
	"github.com/ymmt2005/goint/internal/resolve"
	"github.com/ymmt2005/goint/internal/suite"
	"github.com/ymmt2005/goint/internal/syntax"
)

const checkUsage = `goint check [PATH...] [flags]

Checks what a goint.yaml lists. PATH is a directory with such a file, or a file like it with another name.
DIR/... stands for every goint.yaml below a directory, but for those in directories with the name vendor or
node_modules or with one that starts with . or _, and those in other Git repositories. The default is the
current directory. The .qnt files of the same directory have the modules.

  - A model must hold: every invariant is true in every state, and some state reaches each observation. This
    leaves out those that an import hides or gives a prefix. goint names such invariants. The temporal
    properties that the list names must hold, too.
  - A variant of a model must break some of these properties, and may have to keep others.
  - A mutant is a model with a small change, which a comment with //goint:mutant in a spec describes. It must
    break a property, or else the model does not check the changed rule at all. Some model of the list must
    check each mutant.
  - Something must break each invariant, since it could be true for no good reason otherwise. And some model
    must check it. Something must also break each temporal property that must hold.
  - The list must have each module with an init, a step, and something to check, unless a model of the list
    imports it. A module in testdata does not have to be a model, too.
  - With DIR/..., each .qnt file below must have a module that a list has or that a listed one imports. A file
    with tests for goint test is fine, too. A module in testdata or a file with tests does not count for what it
    imports, if that has invariants or observations: a model must check them.

goint.schema.json describes the file.

Exit codes:
  0  everything came out as it must
  1  something did not. This includes a wrong name or type in a spec, and a module, a name or a text in
     the list that no spec has
  2  there is no answer, since the arguments are wrong, goint cannot read the list, a spec next to it or a
     mutant in one, or there is nothing to check

Flags:
`

// job is one entry of a goint.yaml, and what must come out of it.
type job struct {
	name string
	// breaks are the invariants that must be false in some state, and the temporal properties that must be false, each on its own. If there are none, those of v must
	// hold, and some state must reach each observation.
	breaks []string
	v      verification
	// unchecked are the invariants that a model does not check, since an import hides them or gives them a prefix.
	unchecked []string
	// err is why it cannot run.
	err error
}

// answer is what came out of a job. problem is empty if this is what must come out.
type answer struct {
	problem string
	// output is that of goint verify.
	output string
	result
}

func checkSuites(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fail := func(err error) int {
		fmt.Fprintf(stderr, "goint check: %v\n", err)
		return exitNoAnswer
	}
	var common verification
	var only *regexp.Regexp
	fs := flag.NewFlagSet("goint check", flag.ContinueOnError)
	fs.Func("run", "check only what has a match of this `regexp` in its line of the output. What the list lacks is left out then, except for a mutant that nothing checks. "+
		"A mutant shows something only if its model holds, so check that, too", func(s string) (err error) {
		if s == "" {
			// It would match everything, and only turn off a part of the checks.
			return errors.New("there is nothing in it")
		}
		only, err = regexp.Compile(s)
		return err
	})
	limits(fs, &common)
	args, err := parseFlags(fs, args, checkUsage, stdout)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		return fail(err)
	}
	if len(args) == 0 {
		args = []string{"."}
	}

	var numbers paths.Numbers
	found, err := findLists(args, &numbers)
	if err != nil {
		return fail(err)
	}

	var jobs []*job
	dirs := directories{numbers: &numbers}
	for _, p := range found.lists {
		d, err := dirs.of(p)
		if err != nil {
			return fail(err)
		}
		js, err := d.jobs(p, common)
		if err != nil {
			return fail(err)
		}
		if len(found.lists) > 1 {
			list := p
			if filepath.Base(p) == listName {
				list = filepath.Dir(p)
			}
			for _, j := range js {
				j.name = list + ": " + j.name
			}
		}
		jobs = append(jobs, js...)
	}
	dirs.warn(stderr)
	// These are the mutants that nothing checks, also if a spec has a mistake.
	idle, unread, err := found.strays(&dirs)
	if err != nil {
		return fail(err)
	}
	gaps := slices.Clone(idle)
	mistaken := false
	for _, d := range dirs.order {
		idle = append(idle, d.idle()...)
		for _, g := range d.gaps() {
			// Several lists can have the same temporal property.
			if !slices.Contains(gaps, g) {
				gaps = append(gaps, g)
			}
		}
		mistaken = mistaken || d.mistaken
	}
	if !mistaken {
		unused, err := found.unused(dirs.order)
		if err != nil {
			return fail(err)
		}
		for _, u := range unused {
			// A mistake in a spec can be there already.
			if !slices.Contains(gaps, u) {
				gaps = append(gaps, u)
			}
		}
	}
	if len(jobs)+len(gaps) == 0 {
		return fail(errors.New("no list has models"))
	}
	if only != nil {
		mistaken = false
		// Nobody knows which mutants a file has that goint cannot read.
		gaps = append(slices.DeleteFunc(idle, func(g string) bool { return !only.MatchString(g) }), unread...)
		jobs = slices.DeleteFunc(jobs, func(j *job) bool { return !only.MatchString(j.name) })
		if len(jobs)+len(gaps) == 0 {
			return fail(fmt.Errorf("nothing matches --run=%s", only))
		}
	}

	heap, end := limitMemory(common.maxMemory)
	defer end()
	failed := 0
	for i, a := range inOrder(len(jobs), func(i int, shared bool) (answer, bool) {
		a := jobs[i].run(ctx, heap, shared)
		return a, a.full
	}) {
		j := jobs[i]
		if ctx.Err() != nil {
			return fail(errors.New("interrupted"))
		}
		if a.problem != "" {
			failed++
			fmt.Fprintf(stdout, "[failure] %s: %s\n", j.name, strings.ReplaceAll(a.problem, "\n", "\n    "))
			indent(stdout, strings.TrimSpace(a.output))
			continue
		}
		fmt.Fprintf(stdout, "[ok] %s (%s)\n", j.name, report.Count(a.states, "state"))
		if len(j.unchecked) > 0 {
			fmt.Fprintf(stdout, notChecked, strings.Join(j.unchecked, ", "))
		}
		a.writeWarnings(stdout)
	}
	for _, g := range gaps {
		fmt.Fprintf(stdout, "[failure] %s\n", g)
	}
	also := ""
	if len(gaps) > 0 {
		also = fmt.Sprintf(", but the list has %s", report.Count(len(gaps), "gap"))
	}
	if mistaken {
		fmt.Fprintln(stdout, "A spec has a mistake, so goint did not look for what the list lacks")
	}
	fmt.Fprintf(stdout, "%d of %d checks came out as they must%s\n", len(jobs)-failed, len(jobs), also)
	if failed+len(gaps) > 0 {
		return exitNo
	}
	return 0
}

// indent writes the lines of a report below another line.
func indent(w io.Writer, text string) {
	for line := range strings.Lines(text) {
		fmt.Fprint(w, strings.TrimRight("    "+line, " \n")+"\n")
	}
}

// notChecked is no warning, since it is how a model imports another for its types, or to do more with it.
const notChecked = "    not checked by these names, since an import hides them or gives them a prefix: %s\n"

// run does what goint verify does, once for each invariant that must be false.
func (j *job) run(ctx context.Context, heap uint64, shared bool) answer {
	if j.err != nil {
		return answer{problem: j.err.Error()}
	}
	verify := func(v verification) (answer, int) {
		var out bytes.Buffer
		v.shared = shared
		code := v.run(ctx, heap, &out, &out)
		a := answer{output: out.String(), result: v.result}
		if code == 0 && len(v.unreached) > 0 {
			a.problem = "no state reaches " + strings.Join(v.unreached, ", ")
		}
		return a, code
	}
	if len(j.breaks) == 0 {
		a, code := verify(j.v)
		switch code {
		case 0:
		case exitNo:
			a.problem = "an invariant is false"
			if a.forever {
				a.problem = "a temporal property is false"
			}
		case exitIncomplete:
			a.problem = "the search stopped at a limit"
		default:
			a.problem = "there is no answer"
		}
		return a
	}
	var last answer
	for _, name := range j.breaks {
		v := j.v
		v.properties = []string{name}
		a, code := verify(v)
		switch code {
		case exitNo:
			last = a
			continue
		case 0:
			a.problem = "nothing breaks " + name
		case exitIncomplete:
			a.problem = "the search stopped at a limit, and nothing broke " + name + " before"
		default:
			a.problem = "there is no answer"
		}
		return a
	}
	return last
}

// directory has the specs of a directory, and what its lists say about them.
type directory struct {
	path string
	// home is the file of each module.
	home    map[string]*syntax.File
	modules []*syntax.Module
	// wrong is a mistake in one of the files.
	wrong error
	// mutants are those in the comments of the files. unchecked says why no list so far checks one of them.
	mutants   []*mutant.Mutant
	unchecked map[*mutant.Mutant]reason
	// checked has the mutants of these comments that a list checks.
	checked map[mutantOf]bool
	// data has the modules of testdata. goint generate checks them.
	data map[string]bool
	// all has what every list checks and breaks.
	all *directories
	// temporal are the temporal properties of the lists.
	temporal []resolve.Property
	// models has what the models of the lists are made of.
	models []parts
	// listed are the modules that a list has, with those that they import.
	listed map[string]bool
	// reported has the files with a model that no list has, and those that do not load.
	reported map[string]bool
	// mistaken is true if a model does not load, so that these are not complete.
	mistaken bool
}

// mutantOf is a mutant in a comment with the module of its model.
type mutantOf struct {
	*mutant.Mutant
	module string
}

// read reads the specs. Several lists can call it.
func (d *directory) read() error {
	if d.home == nil {
		d.wrong = d.readSpecs()
	}
	return d.wrong
}

func (d *directory) readSpecs() error {
	entries, err := os.ReadDir(d.path)
	if err != nil {
		return err
	}
	d.home, d.listed, d.data = map[string]*syntax.File{}, map[string]bool{}, map[string]bool{}
	d.unchecked, d.checked = map[*mutant.Mutant]reason{}, map[mutantOf]bool{}
	var errs []error
	for _, e := range entries {
		// Editors and systems put files of their own there, with a dot before the name.
		if e.IsDir() || filepath.Ext(e.Name()) != ".qnt" || strings.HasPrefix(e.Name(), ".") {
			continue
		}
		f, err := syntax.ParseFile(filepath.Join(d.path, e.Name()))
		if err != nil {
			errs = append(errs, err)
			continue
		}
		ms, err := mutant.Read(f)
		if err != nil {
			errs = append(errs, err)
		}
		for _, m := range ms {
			// assign says why, or takes it out.
			d.unchecked[m] = reason{}
		}
		d.mutants = append(d.mutants, ms...)
		for _, m := range f.Modules {
			if other := d.home[m.Name]; other != nil {
				errs = append(errs, fmt.Errorf("%s and %s both have the module %s", other.Path, f.Path, m.Name))
			}
			d.home[m.Name] = f
			d.modules = append(d.modules, m)
		}
	}
	return errors.Join(errs...)
}

// noModule is the error for a list with a module that no file has.
func (d *directory) noModule(name string) error {
	return fmt.Errorf("no .qnt file in %s has the module %s", d.path, name)
}

// jobs returns the jobs of a list.
func (d *directory) jobs(path string, common verification) ([]*job, error) {
	s, err := d.all.read(path)
	if err != nil {
		return nil, err
	}
	if err := d.read(); err != nil {
		return nil, err
	}
	var jobs []*job
	times := map[string]int{}
	for _, m := range s.Models {
		times[m.Module]++
		d.list(m.Module)
	}
	for _, t := range s.Testdata {
		// Such a module often has an instance of a design with small constants for the data. Only what it imports needs a model.
		d.data[t.Module] = true
	}
	models := make([]*model, len(s.Models))
	for i, m := range s.Models {
		models[i] = d.load(m, common)
	}
	d.assign(models, filepath.Base(path))
	for _, m := range models {
		v := m.v
		add := func(what string, breaks []string, v verification, err error) *job {
			name := m.Module
			if times[m.Module] > 1 {
				name = fmt.Sprintf("%s with %s and %s", m.Module, m.Init, m.Step)
			}
			j := &job{name: name + ": " + what, breaks: breaks, v: v, err: err}
			jobs = append(jobs, j)
			return j
		}
		if v.file == "" {
			add("holds", nil, v, d.noModule(m.Module))
			continue
		}
		var wrong error
		var unchecked []string
		if p, main := m.program, m.main; p == nil {
			// The jobs say why.
			d.mistaken = true
		} else {
			for _, name := range m.Temporal {
				t, ok := main.Property(name)
				if !ok || !t.Temporal {
					wrong = errors.Join(wrong, fmt.Errorf("temporal has %q, which is no name of a temporal definition. Define one, so that breaks can name it, too", name))
					continue
				}
				d.temporal = append(d.temporal, t)
			}
			for _, name := range m.Keeps {
				if t, ok := main.Property(name); ok && t.Temporal {
					d.temporal = append(d.temporal, t)
				}
			}
			if m.Holds() {
				invariants, others := p.Properties(main, "invariant")
				observations, _ := p.Properties(main, "observation")
				names := namesOf(invariants)
				v.temporal = slices.Clone(m.Temporal)
				for _, name := range m.noticing {
					// It could be false without the mutant.
					if isTemporal(main, name) {
						if !slices.Contains(v.temporal, name) {
							v.temporal = append(v.temporal, name)
						}
					} else if !slices.Contains(names, name) {
						names = append(names, name)
						v.invariants = names
					}
				}
				d.note(d.all.checked, main, names)
				// A model that shows only what is possible is fine.
				v.noInvariant = len(names) == 0
				if wrong == nil && len(names)+len(v.temporal)+len(observations) == 0 {
					wrong = errors.New("it has no invariant and no observation without a prefix, and the list names no temporal property")
				}
				for _, inv := range others {
					// A mutant can name one with its prefix.
					if !slices.ContainsFunc(names, func(name string) bool {
						checked, ok := main.Property(name)
						return ok && checked.Copy == inv.Copy
					}) {
						unchecked = append(unchecked, inv.Name)
					}
				}
			}
			d.models = append(d.models, partsOf(p, main, m.Init, m.Step))
			d.note(d.all.checked, main, m.Keeps)
			d.note(d.all.broken, main, m.Breaks)
			d.note(d.all.broken, main, m.noticing)
		}
		if m.Holds() {
			add("holds", nil, v, wrong).unchecked = unchecked
		}
		breaking := m.breaking()
		if len(m.Breaks) > 0 {
			add("breaks "+strings.Join(m.Breaks, ", "), m.Breaks, breaking, nil)
		}
		if len(m.Keeps) > 0 {
			keeping := breaking
			keeping.properties = m.Keeps
			add("keeps "+strings.Join(m.Keeps, ", "), nil, keeping, nil)
		}
		for _, mu := range m.mutants {
			breaking.read = mu.read
			what := fmt.Sprintf("mutant %q breaks %s", mu.name, strings.Join(mu.breaks, ", "))
			add(what, mu.breaks, breaking, mu.err)
		}
	}
	return jobs, nil
}

// model is a model of a list.
type model struct {
	suite.Model
	// v is what goint verify needs to know. Its file is empty if no file has the module.
	v verification
	// program and main are nil if there is a mistake in the spec.
	program *resolve.Program
	main    *resolve.Module
	mutants []change
	// noticing are the properties that the mutants must break.
	noticing []string
}

// change is a mutant of a model, from the list or from a comment in a spec.
type change struct {
	name   string
	breaks []string
	// read reads the files with the change. If this is not possible, err says why.
	read func(path string) ([]byte, error)
	err  error
}

// load finds the module of a model, and the mutants that the list has for it.
func (d *directory) load(m suite.Model, common verification) *model {
	out := &model{Model: m, v: common}
	out.v.main, out.v.init, out.v.step, out.v.read, out.v.quiet = m.Module, m.Init, m.Step, os.ReadFile, true
	f := d.home[m.Module]
	if f == nil {
		return out
	}
	out.v.file = f.Path
	if p, err := resolve.Load(f.Path); err == nil {
		out.program = p
		out.main, _ = p.Main(m.Module)
	}
	for _, mu := range m.Mutants {
		c := change{name: mu.Name, breaks: mu.Breaks}
		c.read, c.err = mutated(d.path, filepath.Base(f.Path), mu)
		out.mutants = append(out.mutants, c)
		out.noticing = append(out.noticing, mu.Breaks...)
	}
	return out
}

// breaking returns how to look for a state or a behavior in which a property is false.
func (m *model) breaking() verification {
	v := m.v
	v.noInvariant, v.noObservations = false, true
	return v
}

// assign gives the mutants in the comments of the directory to models of a list. It never guesses which one the writer of a mutant means.
func (d *directory) assign(models []*model, list string) {
	// If a module is there several times, the first one of them counts, since a comment only names modules.
	var candidates []*model
	broken := ""
	for _, m := range models {
		switch {
		case !m.Holds() || slices.ContainsFunc(candidates, func(o *model) bool { return o.Module == m.Module }):
		case m.main == nil:
			broken = cmp.Or(broken, m.Module)
		default:
			candidates = append(candidates, m)
		}
	}
	for _, mu := range d.mutants {
		var using, fit []*model
		var names []string
		var missing string
		for _, m := range candidates {
			if !mu.For(m.program, m.main, d.all.numbers) {
				continue
			}
			using = append(using, m)
			if name := mu.Missing(m.main); name != "" {
				missing = cmp.Or(missing, name)
				continue
			}
			fit = append(fit, m)
			names = append(names, m.Module)
		}
		var err error
		if slices.ContainsFunc(models, func(o *model) bool {
			// A name in a comment has only single spaces.
			return slices.Contains(names, o.Module) && slices.ContainsFunc(o.Mutants, func(x suite.Mutant) bool { return strings.Join(strings.Fields(x.Name), " ") == mu.Name })
		}) {
			err = fmt.Errorf("%v: %s has this mutant, too. Delete it there", mu.Pos, list)
		}
		why := reason{weight: 3}
		switch {
		case len(fit) == 1 || len(fit) > 0 && err != nil:
			m := fit[0]
			at, statErr := os.Stat(mu.Pos.File.Path)
			c := change{name: mu.Name, breaks: mu.Breaks, read: changed([]changedFile{{at, mu.Source()}}), err: cmp.Or(err, statErr)}
			if at := (mutantOf{mu, m.Module}); c.err != nil || !d.checked[at] {
				d.checked[at] = true
				m.mutants = append(m.mutants, c)
				m.noticing = append(m.noticing, mu.Breaks...)
			}
			delete(d.unchecked, mu)
			continue
		case len(fit) > 1:
			why.text = fmt.Sprintf("the list has several models for it, so say which one with //@model: %s", strings.Join(names, ", "))
		case len(using) == 1:
			why.text = fmt.Sprintf("the model %s has no %s", using[0].Module, missing)
		case len(using) > 1:
			why.text = fmt.Sprintf("no model has %s", strings.Join(mu.Breaks, " and "))
		case broken != "":
			why = reason{fmt.Sprintf("the model %s has a mistake, so goint does not know what it uses", broken), 2}
		case mu.Model != "":
			why = reason{fmt.Sprintf("the list has no model %s that must hold and uses the module %s", mu.Model, mu.Module), 1}
		default:
			why = reason{fmt.Sprintf("the list has no model that must hold and uses the module %s", mu.Module), 1}
		}
		if before, ok := d.unchecked[mu]; ok && before.weight <= why.weight {
			d.unchecked[mu] = why
		}
	}
}

// reason says why a list does not check a mutant.
type reason struct {
	text string
	// weight is larger if the list has more to do with the mutant. Then this reason counts, and not that of another list.
	weight int
}

// list notes that a list has a module, and so all that it imports.
func (d *directory) list(module string) {
	if d.listed[module] {
		return
	}
	d.listed[module] = true
	for _, m := range d.modules {
		if m.Name != module {
			continue
		}
		for _, i := range m.Decls {
			if i.Kind == syntax.Import || i.Kind == syntax.Instance || i.Kind == syntax.Export {
				d.list(i.Module)
			}
		}
	}
}

// parts are what a model consists of, each as resolve.Property.Copy.
type parts struct {
	init, step string
	properties []string
}

func partsOf(p *resolve.Program, m *resolve.Module, init, step string) parts {
	// These are empty if they are expressions or not there.
	i, _ := m.Property(init)
	s, _ := m.Property(step)
	out := parts{init: i.Copy, step: s.Copy}
	for _, qualifier := range []string{"invariant", "observation"} {
		ps, _ := p.Properties(m, qualifier)
		for _, p := range ps {
			out.properties = append(out.properties, p.Copy)
		}
	}
	return out
}

// lost returns the models that no list has.
func (d *directory) lost() []string {
	var out []string
	broken := map[string]bool{}
	d.reported = map[string]bool{}
	for _, m := range d.modules {
		file := d.home[m.Name].Path
		if d.listed[m.Name] || d.data[m.Name] || broken[file] {
			continue
		}
		p, err := resolve.Load(file)
		if err != nil {
			broken[file], d.reported[file] = true, true
			out = append(out, err.Error())
			continue
		}
		main, err := p.Main(m.Name)
		if err != nil {
			out = append(out, err.Error())
			continue
		}
		it := partsOf(p, main, "init", "step")
		if it.init == "" || it.step == "" || len(it.properties) == 0 {
			continue
		}
		// A module with tests of a model imports all of it.
		if !slices.ContainsFunc(d.models, func(o parts) bool {
			return o.init == it.init && o.step == it.step &&
				!slices.ContainsFunc(it.properties, func(p string) bool { return !slices.Contains(o.properties, p) })
		}) {
			d.reported[file] = true
			out = append(out, fmt.Sprintf("%v: the list does not have the module %s", m.Pos, m.Name))
		}
	}
	return out
}

// gaps returns the models that no list has, the invariants that no list checks or breaks, and the temporal properties that a list checks and nothing breaks.
func (d *directory) gaps() []string {
	if d.mistaken {
		return nil
	}
	out := d.lost()
	missing := func(pos syntax.Pos, in map[declared]bool, what, name string) {
		if at, err := d.all.declared(pos); err != nil || !in[at] {
			out = append(out, fmt.Sprintf("%v: %s %s", pos, what, name))
		}
	}
	for _, m := range d.modules {
		for _, inv := range m.Decls {
			if inv.Kind == syntax.OpDef && inv.Qualifier == "invariant" {
				missing(inv.Pos, d.all.checked, "no model that must hold has the invariant", inv.Name)
				missing(inv.Pos, d.all.broken, "no variant and no mutant breaks the invariant", inv.Name)
			}
		}
	}
	for _, p := range d.temporal {
		// Several models can have it, also in other directories.
		if at, err := d.all.declared(p.Pos); err == nil {
			if d.all.asked[at] {
				continue
			}
			d.all.asked[at] = true
		}
		missing(p.Pos, d.all.broken, "no variant and no mutant breaks the temporal property", p.Decl)
	}
	return append(out, d.idle()...)
}

// idle returns a gap for each mutant that no list checks.
func (d *directory) idle() []string {
	var out []string
	for _, mu := range d.mutants {
		if why, ok := d.unchecked[mu]; ok {
			out = append(out, gapOf(mu, why.text))
		}
	}
	return out
}

func gapOf(m *mutant.Mutant, why string) string {
	return fmt.Sprintf("%v: nothing checks the mutant %q: %s", m.Pos, m.Name, why)
}

// note adds the definitions that some names of a module stand for.
func (d *directory) note(to map[declared]bool, m *resolve.Module, names []string) {
	for _, n := range names {
		if p, ok := m.Property(n); ok {
			if at, err := d.all.declared(p.Pos); err == nil {
				to[at] = true
			}
		}
	}
}

// mutated returns how to read the files of a directory with the changes of a mutant from a list. file is the one with the module.
func mutated(dir, file string, mu suite.Mutant) (func(path string) ([]byte, error), error) {
	changes, err := mu.Apply(file, func(name string) (string, error) {
		path := filepath.Join(dir, name)
		b, err := os.ReadFile(path)
		return string(b), noFile(path, err)
	})
	if err != nil {
		return nil, err
	}
	var files []changedFile
	for name, text := range changes {
		is, err := os.Stat(filepath.Join(dir, name))
		if err != nil {
			return nil, err
		}
		files = append(files, changedFile{is, text})
	}
	return changed(files), nil
}

// changedFile is a file that has another text for a mutant.
type changedFile struct {
	is   os.FileInfo
	text string
}

// changed returns how to read files if some have another text.
func changed(files []changedFile) func(path string) ([]byte, error) {
	return func(path string) ([]byte, error) {
		// An import can lead to the file in another way.
		is, err := os.Stat(path)
		if err != nil {
			return nil, err
		}
		for _, f := range files {
			if os.SameFile(f.is, is) {
				return []byte(f.text), nil
			}
		}
		return os.ReadFile(path)
	}
}
