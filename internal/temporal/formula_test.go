package temporal_test

import (
	"testing"

	"github.com/ymmt2005/goint/internal/temporal"
)

// Most steps of a proof have no formula, and the tests print them all.
func TestStringOfNoFormula(t *testing.T) {
	var f *temporal.Formula
	// Not through fmt, which would hide a fault.
	if got := f.String(); got != "<nil>" {
		t.Errorf("got %q", got)
	}
}
