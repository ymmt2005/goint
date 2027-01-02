package model

import (
	"testing"

	"github.com/ymmt2005/goint/modeltest"
)

func TestModel(t *testing.T) { modeltest.Check[*Printer](t, ".") }
