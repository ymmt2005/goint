package conformance

import (
	"errors"
	"fmt"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/specgen"
)

// TestNamesRandom compares random properties with the same ones without any names. Most of the bugs in the translation could only show where several kinds of names come together.
func TestNamesRandom(t *testing.T) {
	var holds, violated, mistakes, refused atomic.Int64
	t.Run("specs", func(t *testing.T) {
		for w := range uint64(8) {
			t.Run(fmt.Sprint(w), func(t *testing.T) {
				t.Parallel()
				for i := range uint64(600) {
					partial := i%2 == 0
					spec := specgen.NewNamed(w*10_000+i, 5, partial)
					if len(spec.Text(true)) > 8000 {
						// This would only be slow.
						continue
					}
					answer := func(plain bool) (string, error) {
						p, main, err := specgen.Load(map[string]string{"main.qnt": spec.Text(plain)})
						if err != nil {
							t.Fatalf("%v\n%s", err, spec.Text(plain))
						}
						return decide(t.Context(), p, main, "step", "p")
					}
					got, err := answer(false)
					want, plainErr := answer(true)
					switch m := (*exec.Mistake)(nil); {
					case errors.As(err, &m) && partial:
						// A condition evaluates the arguments of a call first, also if the written out text does not need them.
						mistakes.Add(1)
					case err != nil && (plainErr != nil || strings.Contains(err.Error(), "enabled is only possible")):
						// An argument that nothing uses can have an enabled, too.
						refused.Add(1)
					case err != nil || plainErr != nil || got != want:
						t.Errorf("goint says %s: %v, and without names %s: %v\n%s\n%s", got, err, want, plainErr, spec.Text(false), spec.Text(true))
					case got == Holds:
						holds.Add(1)
					default:
						violated.Add(1)
					}
				}
			})
		}
	})
	t.Logf("%d hold, %d are violated, %d have a mistake, and %d are refused", holds.Load(), violated.Load(), mistakes.Load(), refused.Load())
	if holds.Load() < 400 || violated.Load() < 200 || mistakes.Load() < 20 {
		t.Error("this compares too little")
	}
}
