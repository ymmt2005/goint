package check

import (
	"fmt"
	"maps"
	"slices"
	"strings"
)

// unexplained is what describe says of a step without an explanation.
const unexplained = "the step has no explanation"

// describe returns everything in a result as text.
func describe(r *Result) string {
	var b strings.Builder
	fmt.Fprintf(&b, "%d states, depth %d, complete %v\n", r.States, r.Depth, r.Complete)
	for _, traces := range []map[string]*Trace{r.Violated, r.Reached} {
		for _, name := range slices.Sorted(maps.Keys(traces)) {
			fmt.Fprintf(&b, "%s:\n", name)
			for i, s := range traces[name].States {
				fmt.Fprintf(&b, "  %d:", i)
				for j, v := range s {
					fmt.Fprintf(&b, " %s = %v", traces[name].Vars[j], v)
				}
				b.WriteString("\n")
				if traces[name].Steps[i] == nil {
					b.WriteString("    " + unexplained + "\n")
				}
				for _, e := range traces[name].Steps[i] {
					fmt.Fprintf(&b, "    %v %v\n", e, e.Depth)
				}
			}
		}
	}
	if r.Mistake != nil {
		fmt.Fprintf(&b, "%v at %v\n", r.Mistake, r.Mistake.Trace.States)
	}
	return b.String()
}
