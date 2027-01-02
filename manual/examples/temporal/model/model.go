// Package model is one printer for two people, as ../printer.qnt, which does not have OneByOne. It is a port for an experiment with models in Go, see docs/gointml.md.
package model

import "github.com/ymmt2005/goint/spec"

// Printer is the state.
type Printer struct {
	// Waiting has those who have asked for a page and do not have it yet.
	Waiting spec.Set[string]
}

func people() spec.Set[string] { return spec.SetOf("ann", "bob") }

func (p *Printer) Init() {}

func (p *Printer) Step() {
	person := spec.OneOf(people())
	spec.Any(
		// Nobody has to ask.
		func() { p.Ask(person) },
		func() {
			//goint:mutant the printer forgets somebody
			//@breaks Served
			//@- spec.WeakFair(person)
			//@+ spec.WeakFair()
			spec.WeakFair(person)
			p.Print(person)
		},
	)
}

func (p *Printer) Ask(person string) {
	spec.RefuseIf(p.Waiting.Has(person))
	p.Waiting.Add(person)
}

func (p *Printer) Print(person string) {
	spec.RefuseIf(!p.Waiting.Has(person))
	p.Waiting.Remove(person)
}

// Served: whoever waits gets the page at some time.
func (p *Printer) Served() spec.Temporal {
	return spec.ForEach(people(), func(person string) spec.Temporal {
		return spec.LeadsTo(
			func() bool { return p.Waiting.Has(person) },
			func() bool { return !p.Waiting.Has(person) },
		)
	})
}

// OneByOne: in each step, one person asks or gets a page.
func (p *Printer) OneByOne(next *Printer) bool {
	return next.Waiting.Minus(p.Waiting).Len()+p.Waiting.Minus(next.Waiting).Len() == 1
}
