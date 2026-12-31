package datafile

import (
	"fmt"
	"math"
	"strings"
)

// defaultMaxSteps is how many steps the histories of a module can have if nobody says something else.
const defaultMaxSteps = 100_000

// enough is how many steps goint tries to have before it gives up to count them. All of them can be more than the memory has room for.
func enough(limit int) int {
	const times = 20
	return max(defaultMaxSteps, min(limit, math.MaxInt/times)) * times
}

// tried ends a message about a choice for which goint gave up. It can be that another one fits.
const tried = "goint looked for histories with all of them, and gave up at %d steps"

// stepsError says that the histories need more steps than they can have.
type stepsError struct {
	// Limit is how many they can have, and Need how many they need, or 0 if goint gave up before it had all.
	Limit, Need int
	// Few says that not even the steps that a limit of the user must have room for fit.
	Few bool
	// Missing is how many of the Pairs do not fit. Facts alone and mutants do not count.
	Missing, Pairs int
	// Most are the variables with the most facts.
	Most []string
	// Key is how the user can set the limit.
	Key string
}

func (e *stepsError) Error() string {
	most, part := "", percent(e.Missing, e.Pairs)
	if len(e.Most) > 0 {
		most = "\nMost facts come from " + strings.Join(e.Most, ", ") + "."
	}
	switch {
	case e.Few && e.Need == 0:
		return fmt.Sprintf("the mutants and the facts do not fit into %d steps, not even each of them once. "+tried+". Make the model smaller.%s", e.Limit, enough(e.Limit), most)
	case e.Few:
		return fmt.Sprintf("the histories need %d steps to have each mutant and each fact once, and the limit is %d. Set %s to %d or more.%s", e.Need, e.Limit, e.Key, e.Need, most)
	case e.Need == 0:
		return fmt.Sprintf("%s of the pairs of facts do not fit into %d steps. "+tried+". Set %s to %d to accept this.%s", part, e.Limit, enough(e.Limit), e.Key, e.Limit, most)
	}
	return fmt.Sprintf("%s of the pairs of facts do not fit into %d steps. Set %s to %d to have all of them, or to %d to accept this.%s", part, e.Limit, e.Key, e.Need, e.Limit, most)
}

// accepted is the error as a note, after the user has set the limit.
func (e *stepsError) accepted() string {
	part := percent(e.Missing, e.Pairs)
	if e.Need == 0 {
		return fmt.Sprintf("%s of the pairs of facts do not fit into %d steps. "+tried, part, e.Limit, enough(e.Limit))
	}
	return fmt.Sprintf("%s of the pairs of facts do not fit into %d steps. %d have room for all of them", part, e.Limit, e.Need)
}

// percent returns how much a part is, and never rounds something to nothing or to everything.
func percent(part, of int) string {
	switch p := 100 * float64(part) / float64(of); {
	case p < 1:
		return "less than 1%"
	default:
		return fmt.Sprintf("%d%%", min(int(math.Round(p)), 99))
	}
}
