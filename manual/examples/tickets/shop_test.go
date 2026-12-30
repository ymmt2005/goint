package tickets

import (
	"fmt"
	"maps"
	"testing"

	"github.com/ymmt2005/goint/mbt"
)

// state has the variables of the spec.
type state struct {
	Sold int                    `json:"sold"`
	Page map[string]mbt.Variant `json:"page"`
}

// buyer is what each action of the spec gets.
type buyer struct {
	Name string `json:"b"`
}

func TestShop(t *testing.T) {
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "tickets_histories.qnt"}) {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			shop := &Shop{Seats: 1}
			// step makes step n of the history happen in the shop.
			step := func(n int) error {
				var by buyer
				if err := h.Steps[n].With(&by); err != nil {
					return err
				}
				switch h.Steps[n].Action {
				case "choose":
					return shop.Choose(by.Name)
				case "pay":
					ok, err := shop.Pay(by.Name)
					// The buyer has got a ticket if the shop of the spec has sold one.
					if want := h.States[n].Sold > h.States[n-1].Sold; ok != want {
						return fmt.Errorf("a ticket for %s: %v, want %v", by.Name, ok, want)
					}
					return err
				}
				return fmt.Errorf("there is no step %v", h.Steps[n])
			}
			h.Replay(t, step, func(want state) error { return compare(shop, want.Sold, want.Page) })
		})
	}
}

// compare compares the shop with a state of the spec.
func compare(shop *Shop, sold int, want map[string]mbt.Variant) error {
	page := map[string]mbt.Variant{"ann": "Choosing", "bob": "Choosing"}
	for buyer, p := range shop.page {
		page[buyer] = mbt.Variant(p)
	}
	if shop.sold != sold || !maps.Equal(page, want) {
		return fmt.Errorf("the shop has sold %d, %v, want %d, %v", shop.sold, page, sold, want)
	}
	return nil
}
