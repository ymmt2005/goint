package model

import (
	"testing"

	"github.com/ymmt2005/goint/modeltest"
)

func TestModel(t *testing.T) { modeltest.Check[*Shop](t, ".") }

// Both choose the last seat before one of them pays.
func TestLastSeat(t *testing.T) {
	var s Shop
	s.Init(Settings["one seat"])
	s.Choose("ann")
	s.Choose("bob")
	if !s.Pay("ann") {
		t.Error("ann has paid first, and has no ticket")
	}
	if s.Pay("bob") {
		t.Error("bob has got a ticket, too")
	}
	if s.Sold != 1 {
		t.Errorf("%d tickets are sold, want 1", s.Sold)
	}
}

func TestTooLate(t *testing.T) {
	var s Shop
	s.Init(Settings["one seat"])
	s.Choose("ann")
	s.Pay("ann")
	modeltest.Refuses(t, &s, func() { s.Choose("bob") })
}
