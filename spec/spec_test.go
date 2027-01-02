package spec_test

import (
	"testing"

	"github.com/ymmt2005/goint/spec"
)

func TestTwoMarksOnOneLine(t *testing.T) {
	func() { spec.WeakFair("ann"); spec.WeakFair("ann") }()
	if m := spec.Marks(); len(m) != 2 || m[0] == m[1] {
		t.Errorf("these are not two marks: %v", m)
	}
}
