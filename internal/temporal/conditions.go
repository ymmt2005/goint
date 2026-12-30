package temporal

// MergeConditions returns a function that writes a formula with fewer different conditions: one that is the same as another one for all steps, or always true or false, goes away. The new formula has the
// same value at each place of each behavior. This is Theorem 8 in docs/temporal.md, and TestLean compares the function with the one in proofs/Goint/Conditions.lean.
//
// conditions is how many there are. A part that the old formula has in several places is also only one part of the new one. Without this, a formula with many Iff in each other would be too large.
func MergeConditions(g *Graph, conditions int, stop Stop) (func(*Formula) *Formula, error) {
	by := make([]*Formula, conditions)
	first := map[string]*Formula{}
	var key []byte
	for i := range by {
		if err := stop(0); err != nil {
			return nil, err
		}
		column := NewSet(len(g.True))
		trues := 0
		for k, set := range g.True {
			if set.Has(i) {
				column.Add(k)
				trues++
			}
		}
		key = column.AppendTo(key[:0])
		same := first[string(key)]
		switch {
		case trues == 0:
			same = False
		case trues == len(g.True):
			same = True
		case same == nil:
			same = Cond(i)
			first[string(key)] = same
		}
		by[i] = same
	}
	done := map[*Formula]*Formula{}
	var write func(f *Formula) *Formula
	write = func(f *Formula) *Formula {
		if f.Op == OpCond {
			return by[f.Cond]
		}
		out := done[f]
		if out == nil {
			out = &Formula{Op: f.Op}
			for _, a := range f.Args {
				out.Args = append(out.Args, write(a))
			}
			done[f] = out
		}
		return out
	}
	return write, nil
}
