package conformance

import (
	"fmt"
	"hash/fnv"
	"maps"
	"slices"

	"github.com/ymmt2005/goint/internal/specgen"
)

// Random is what Quint and TLC answer about random specs. The specs are not here, since package specgen writes the same ones again.
type Random struct {
	// Quint is the version of Quint.
	Quint string `json:"quint"`
	// Batches has the answers by the kind and the number of a batch.
	Batches map[RandomKind]map[int]RandomAnswers `json:"batches"`
}

// RandomAnswers are those about one batch.
type RandomAnswers struct {
	// Specs is the hash of the specs. If the generator changes, the answers are about others.
	Specs string `json:"specs"`
	// Answers has one for each question of the batch. What they are depends on the kind.
	Answers []string `json:"answers"`
}

// RandomKind says what the specs of a batch have, and what the questions are.
type RandomKind string

const (
	// The values of expressions, by the evaluator in TypeScript. An answer is a hash of the value, or the code of the error.
	RandomValues   RandomKind = "values"   // expressions in one module
	RandomFailures RandomKind = "failures" // the same, and some have no value
	RandomLibrary  RandomKind = "library"  // the definitions are in modules that import each other
	RandomPairs    RandomKind = "pairs"    // each construct in each place of every other one
	// The results of tests, by the evaluator in TypeScript: Passed or the code of the error.
	RandomTests RandomKind = "tests"
	// The number of states and whether each invariant holds, by TLC: Holds or Violated. There are no answers if Quint cannot translate the spec.
	RandomModels RandomKind = "models"
	// Whether temporal properties hold, by TLC: Holds, Violated or Refused.
	RandomTemporal RandomKind = "temporal"
	// The trees of texts, by quint parse. An answer is a hash of the tree, or Refused.
	RandomSentences RandomKind = "sentences" // what the grammar allows
	RandomDamaged   RandomKind = "damaged"   // one or two tokens are not where they were
	// Whether quint typecheck accepts specs with one small change: Accepted or Refused.
	RandomChanged RandomKind = "changed"
)

const (
	Passed   = "ok"
	Holds    = "holds"
	Violated = "violated"
	Refused  = "-"
	Fails    = "mistake"
	Accepted = "ok"
)

// perText is how many texts a batch of a kind with one question for each text has.
const perText = 100

// RandomBatches returns the number of batches of each kind that the suite records.
func RandomBatches() map[RandomKind]int {
	return map[RandomKind]int{
		RandomValues:    40,
		RandomFailures:  20,
		RandomLibrary:   30,
		RandomPairs:     (len(specgen.Uses()) + perText - 1) / perText,
		RandomTests:     50,
		RandomModels:    60,
		RandomTemporal:  60,
		RandomSentences: 30,
		RandomDamaged:   20,
		RandomChanged:   40,
	}
}

// RandomBatch is a batch of specs. One of the fields is there.
type RandomBatch struct {
	Values *specgen.Values
	Model  *specgen.Model
	Texts  []string

	Temporal *specgen.Temporal
}

// NewRandomBatch writes the specs of a batch.
func NewRandomBatch(kind RandomKind, number int) *RandomBatch {
	seed := uint64(number)
	texts := func(write func(seed uint64) string) *RandomBatch {
		b := &RandomBatch{}
		for i := range uint64(perText) {
			b.Texts = append(b.Texts, write(seed*perText+i))
		}
		return b
	}
	switch kind {
	case RandomValues, RandomFailures:
		return &RandomBatch{Values: specgen.NewValues(seed, 25, 4, kind == RandomFailures)}
	case RandomLibrary:
		return &RandomBatch{Values: specgen.NewLibrary(seed, 25, 3)}
	case RandomPairs:
		uses := specgen.Uses()
		return &RandomBatch{Values: specgen.NewPairs(seed, uses[number*perText:min(len(uses), (number+1)*perText)])}
	case RandomTests:
		return &RandomBatch{Model: specgen.NewModel(seed, specgen.Options{Depth: 3, Tests: 6})}
	case RandomModels:
		return &RandomBatch{Model: specgen.NewModel(seed, specgen.Options{Depth: 3, Passed: true, Nested: true, Translatable: true})}
	case RandomTemporal:
		return &RandomBatch{Temporal: specgen.NewTemporal(seed, 8, 1+number%3)}
	case RandomSentences, RandomDamaged:
		return texts(func(seed uint64) string {
			text, _ := specgen.Sentence(seed, kind == RandomDamaged)
			return text
		})
	case RandomChanged:
		return texts(specgen.Changed)
	}
	panic("there is no kind " + string(kind))
}

// Hash returns that of the specs.
func (b *RandomBatch) Hash() string {
	switch {
	case b.Temporal != nil:
		return Hash(b.Temporal.Text(b.Temporal.Names...))
	case b.Values != nil:
		return Hash(b.Values.Text)
	case b.Model != nil:
		var all []string
		for _, name := range slices.Sorted(maps.Keys(b.Model.Files)) {
			all = append(all, name, b.Model.Files[name])
		}
		return Hash(all...)
	}
	return Hash(b.Texts...)
}

// Hash returns a short text that is probably another one for other texts.
func Hash(texts ...string) string {
	h := fnv.New64a()
	for _, t := range texts {
		fmt.Fprintf(h, "%d %s", len(t), t)
	}
	return fmt.Sprintf("%016x", h.Sum64())[:8]
}

// HashTree returns the hash of a tree.
func HashTree(t Tree) string {
	var all []string
	for _, name := range slices.Sorted(maps.Keys(t)) {
		lines := slices.Clone(t[name])
		slices.Sort(lines)
		all = append(append(all, name), lines...)
	}
	return Hash(all...)
}
