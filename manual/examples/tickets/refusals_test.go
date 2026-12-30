package tickets

import (
	"fmt"
	"testing"

	"github.com/ymmt2005/goint/mbt"
)

func TestRefusals(t *testing.T) {
	type state struct {
		Did struct {
			Step    string `json:"step"`
			Buyer   string `json:"buyer"`
			Refused bool   `json:"refused"`
		} `json:"did"`
		Sold int                    `json:"sold"`
		Page map[string]mbt.Variant `json:"page"`
	}
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "tickets_histories.qnt", Module: "tickets_refusals"}) {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			shop := &Shop{Seats: 1}
			step := func(n int) error {
				did := h.States[n].Did
				var err error
				switch did.Step {
				case "choose":
					err = shop.Choose(did.Buyer)
				case "pay":
					_, err = shop.Pay(did.Buyer)
				default:
					return fmt.Errorf("there is no step %q", did.Step)
				}
				if refused := err != nil; refused != did.Refused {
					return fmt.Errorf("%s by %s is refused: %v, want %v", did.Step, did.Buyer, refused, did.Refused)
				}
				return nil
			}
			h.Replay(t, step, func(want state) error { return compare(shop, want.Sold, want.Page) })
		})
	}
}
