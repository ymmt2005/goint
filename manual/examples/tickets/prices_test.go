package tickets

import (
	"testing"

	"github.com/ymmt2005/goint/mbt"
)

func TestPrice(t *testing.T) {
	type priceCase struct {
		Age    int  `json:"age"`
		Member bool `json:"member"`
		Want   int  `json:"want"`
	}
	for _, c := range mbt.Cases[[]priceCase](t, mbt.Spec{File: "prices.qnt"}) {
		if got := Price(c.Age, c.Member); got != c.Want {
			t.Errorf("%+v: got %d", c, got)
		}
	}
}
