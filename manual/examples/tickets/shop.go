// Package tickets is the example of the manual: a shop that must not sell a seat twice.
package tickets

import "errors"

// Shop sells the tickets for a show.
type Shop struct {
	Seats int

	sold int
	page map[string]string
}

var errSoldOut = errors.New("sold out")

// Choose lets a buyer go on to pay.
func (s *Shop) Choose(buyer string) error {
	if s.sold >= s.Seats {
		return errSoldOut
	}
	if s.page == nil {
		s.page = map[string]string{}
	}
	s.page[buyer] = "Paying"
	return nil
}

// Pay takes a payment. Without a seat, the buyer gets the money back.
func (s *Shop) Pay(buyer string) error {
	s.page[buyer] = "Done"
	if s.sold >= s.Seats {
		return errSoldOut
	}
	s.sold++
	return nil
}
