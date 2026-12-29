package temporal

// Step is one step of a proof that a property is true. docs/temporal.md has the rules, and says why they are right. The checker uses "marks" and "elsewhere" for nodes by itself, so no step is for these.
//
// A proof is a list of steps. Each step is about one thing that must be shown, and can leave others: that a problem has no solution, or that the steps between some nodes have no witness for a condition. The first step is for the problem that the property is false. What a step leaves comes next, in order,
// and all of it before what was left before.
type Step struct {
	Rule Rule
	// On is the formula of Either, Steady or Choose. The checker compares formulas after it has made them simpler.
	On *Formula
	// Nodes is for Paths.
	Nodes *Nodes
	// Number is for Paths and Avoid. It has a number for each node, and no step leads to a higher one. For Paths, 0 stands for a node that no path from a start reaches. For Avoid, it has only the nodes that the step is about, in their order.
	Number []uint32
	// Marks is the set of marks for Avoid. It is a set for as many numbers as there are marks, or for one if there are none.
	Marks Set
}

// Rule is a rule for a problem, or for a condition and the steps between some nodes.
type Rule int

const (
	// Never is for a problem that is done: a formula cannot have its value, or everything about the problem is shown elsewhere.
	Never Rule = iota
	// Either leaves a problem for each part of a formula: one of them must have the value. If one of them has it anyway, it leaves only the problem without this formula.
	Either
	// Steady leaves a problem in which a steady formula is true, and one in which it is false.
	Steady
	// Settle leaves the problem with a steady formula in place of each one for which Either makes cases, if the graph has one that always has the same value.
	Settle
	// Paths is "order" for the nodes of a problem. It goes from a problem to the paths of nodes. It leaves each number of nodes for which the marks do not rule out the condition of the problem, from the lowest number up.
	Paths
	// Avoid is "avoid", and then "order" for the steps that are left. As Paths, it gives new numbers to the nodes, and leaves some of these.
	Avoid
	// Choose leaves a condition for each part of an "or", if the marks do not rule it out and it is not shown elsewhere.
	Choose
)

// Nodes says what the nodes are. A node is a state with a bit for some formulas.
type Nodes struct {
	// Parts are the formulas with a free bit. A node has the number state<<len(Parts) | the bits.
	Parts []*Formula
	// Fixed are formulas of the problem that have the same value in all nodes: always(a) that should be true, and eventually(a) that should be false.
	Fixed []*Formula
	// Often are the formulas always(eventually(a)) and eventually(always(a)) that are outside of all temporal operators. The mark of Parts[i] has the number i, and that of Often[i] the number len(Parts)+i.
	Often []*Formula
}
