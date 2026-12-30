// Package tickets is the example of the manual: a shop that must not sell a seat twice.
package tickets

import "errors"

// Shop sells the tickets for a show.
type Shop struct {
	Seats int

	sold int
	page map[string]string
}

var (
	errSoldOut   = errors.New("sold out")
	errWrongPage = errors.New("not on this page")
)

// Choose lets a buyer go on to pay.
func (s *Shop) Choose(buyer string) error {
	if s.page[buyer] != "" {
		return errWrongPage
	}
	if s.sold >= s.Seats {
		return errSoldOut
	}
	if s.page == nil {
		s.page = map[string]string{}
	}
	s.page[buyer] = "Paying"
	return nil
}

// Pay takes a payment, and says whether the buyer has got a ticket. Without a seat, the buyer gets the money back.
func (s *Shop) Pay(buyer string) (ok bool, err error) {
	if s.page[buyer] != "Paying" {
		return false, errWrongPage
	}
	s.page[buyer] = "Done"
	if s.sold >= s.Seats {
		return false, nil
	}
	s.sold++
	return true, nil
}
