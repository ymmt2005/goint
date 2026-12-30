package tickets

import (
	"fmt"
	"testing"

	"github.com/ymmt2005/goint/mbt"
)

func TestRefusals(t *testing.T) {
	type state struct {
		Why  []string               `json:"why"`
		Sold int                    `json:"sold"`
		Page map[string]mbt.Variant `json:"page"`
	}
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "tickets_histories.qnt", Module: "tickets_refusals"}) {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			shop := &Shop{Seats: 1}
			step := func(n int) error {
				var by buyer
				if err := h.Steps[n].With(&by); err != nil {
					return err
				}
				var ok bool
				var err error
				switch h.Steps[n].Action {
				case "tryToChoose":
					err = shop.Choose(by.Name)
				case "tryToPay":
					ok, err = shop.Pay(by.Name)
				default:
					return fmt.Errorf("there is no step %v", h.Steps[n])
				}
				why := h.States[n].Why
				if refused := err != nil; refused != (len(why) > 0) {
					return fmt.Errorf("the shop refuses %v: %v, and the reasons for it are %v", h.Steps[n], refused, why)
				}
				if want := h.States[n].Sold > h.States[n-1].Sold; ok != want {
					return fmt.Errorf("a ticket for %s: %v, want %v", by.Name, ok, want)
				}
				return nil
			}
			h.Replay(t, step, func(want state) error { return compare(shop, want.Sold, want.Page) })
		})
	}
}
