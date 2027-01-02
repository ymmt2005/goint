// Package model is two people who buy tickets for a show, as ../tickets.qnt. It is a port for an experiment with models in Go, see docs/gointml.md.
package model

import "github.com/ymmt2005/goint/spec"

// Setting is a show.
type Setting struct{ Seats int }

var Settings = map[string]Setting{
	"one seat":  {Seats: 1},
	"two seats": {Seats: 2},
}

// Page is where a buyer is.
type Page string

const (
	Choosing Page = "Choosing"
	Paying   Page = "Paying"
	Done     Page = "Done"
)

// Shop is the state.
type Shop struct {
	Setting Setting
	// Sold is how many tickets are sold.
	Sold int
	// Page has the page that each buyer is on.
	Page spec.Map[string, Page]
}

func (s *Shop) Init(setting Setting) {
	s.Setting = setting
	s.Page.Set("ann", Choosing)
	s.Page.Set("bob", Choosing)
}

func (s *Shop) Step() {
	buyer := spec.OneOf(s.Page.Keys())
	spec.Any(
		func() { s.Choose(buyer) },
		func() { s.Pay(buyer) },
	)
}

// Choose lets a buyer go on to pay if there is a seat.
func (s *Shop) Choose(buyer string) {
	spec.RefuseIf(s.Page.At(buyer) != Choosing)
	spec.RefuseIf(s.Sold >= s.Setting.Seats)
	s.Page.Set(buyer, Paying)
}

// Pay takes a payment, and says whether the buyer has got a ticket. Without a seat, the buyer gets the money back.
func (s *Shop) Pay(buyer string) bool {
	spec.RefuseIf(s.Page.At(buyer) != Paying)
	s.Page.Set(buyer, Done)

	//goint:mutant a payment does not look for a seat
	//@breaks NeverOversold
	//@- s.Sold >= s.Setting.Seats
	//@+ false
	if s.Sold >= s.Setting.Seats {
		return false
	}
	s.Sold++
	return true
}

// NeverOversold: there is a seat for each ticket.
func (s *Shop) NeverOversold() bool { return s.Sold <= s.Setting.Seats }

// SoldOut: the last seat can be sold.
func (s *Shop) SoldOut() { spec.MustObserve(s.Sold == s.Setting.Seats) }
