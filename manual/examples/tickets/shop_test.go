package tickets

import (
	"fmt"
	"maps"
	"testing"

	"github.com/ymmt2005/goint/mbt"
)

// state has the variables of the spec.
type state struct {
	Did struct {
		Step  string `json:"step"`
		Buyer string `json:"buyer"`
	} `json:"did"`
	Sold int                    `json:"sold"`
	Page map[string]mbt.Variant `json:"page"`
}

func TestShop(t *testing.T) {
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "tickets_histories.qnt"}) {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			shop := &Shop{Seats: 1}
			// step makes step n of the history happen in the shop.
			step := func(n int) error {
				did := h.States[n].Did
				switch did.Step {
				case "choose":
					return shop.Choose(did.Buyer)
				case "pay":
					// The spec says whether there was a seat, so compare finds a wrong answer.
					_ = shop.Pay(did.Buyer)
					return nil
				}
				return fmt.Errorf("there is no step %q", did.Step)
			}
			// compare compares the shop with a state of the spec.
			compare := func(want state) error {
				page := map[string]mbt.Variant{"ann": "Choosing", "bob": "Choosing"}
				for buyer, p := range shop.page {
					page[buyer] = mbt.Variant(p)
				}
				if shop.sold != want.Sold || !maps.Equal(page, want.Page) {
					return fmt.Errorf("the shop has sold %d, %v, want %d, %v", shop.sold, page, want.Sold, want.Page)
				}
				return nil
			}
			h.Replay(t, step, compare)
		})
	}
}
