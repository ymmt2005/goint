package specgen

import (
	"testing"
)

// TestSentences checks that sentences use the whole grammar. The conformance suite compares how goint and Quint read them.
func TestSentences(t *testing.T) {
	t.Parallel()
	seen := map[Choice]bool{}
	for seed := range uint64(5000) {
		_, used := Sentence(seed, false)
		for c := range used {
			seen[c] = true
		}
	}
	for _, c := range Choices() {
		if !seen[c] {
			t.Errorf("no sentence uses choice %v of the grammar", c)
		}
	}
}
