package specgen

import (
	"fmt"
	"testing"
)

// TestSameSpecs checks that a seed always gives the same spec, which the answers of Quint in the conformance suite depend on.
func TestSameSpecs(t *testing.T) {
	t.Parallel()
	write := func(seed uint64) string {
		text, _ := Sentence(seed, true)
		return fmt.Sprint(NewValues(seed, 25, 4, true).Text, NewLibrary(seed, 25, 3).Text, NewModel(seed, Options{Depth: 3, Tests: 3}).Files, Changed(seed), text, NewTemporal(seed, 8, 3))
	}
	for seed := range uint64(20) {
		if write(seed) != write(seed) {
			t.Fatalf("seed %d gives several specs", seed)
		}
	}
}
