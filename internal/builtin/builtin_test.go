package builtin

import (
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/value"
)

func TestListsUpTo(t *testing.T) {
	huge := value.Value(value.Int(1 << 40))
	if got := allListsUpTo(value.NewSet(), huge); got.String() != "Set([])" {
		t.Errorf("got %v", got)
	}
	defer func() {
		if e, ok := recover().(*value.Error); !ok || !strings.Contains(e.Error(), "too many") {
			t.Errorf("got %v", e)
		}
	}()
	allListsUpTo(value.NewSet(value.Int(1)), huge)
}
