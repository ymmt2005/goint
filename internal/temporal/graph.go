package temporal

import "encoding/binary"

// Graph has the states and the steps of a spec. From each state there is also the step that stays there, whatever Steps says.
//
// It has a number for each step, its kind, and not the conditions. There are few kinds even in a large graph, and most of the work happens once for each kind.
type Graph struct {
	// Initial are the initial states.
	Initial []uint32
	// To and Kinds have the states after Chunk states in one list, and the kinds of these steps. End has where those of each state end in it. A state occurs only once after another one. A step to the same
	// state can be there, too, and then it has the kind in Stay.
	To, Kinds [][]uint32
	End       []uint32
	// Stay has the kind of the step that stays in a state.
	Stay []uint32
	// True has the conditions that are true for each kind.
	True []Set
}

// Chunk is how many states share a list.
const Chunk = 64

// Len returns the number of states.
func (g *Graph) Len() int { return len(g.End) }

// Steps returns the states after a state, and the kinds of the steps to them.
func (g *Graph) Steps(state uint32) (to, kinds []uint32) {
	from := uint32(0)
	if state%Chunk > 0 {
		from = g.End[state-1]
	}
	end := g.End[state]
	return g.To[state/Chunk][from:end], g.Kinds[state/Chunk][from:end]
}

// Loop is a behavior: some states, and after the last one again those from Back on, forever.
type Loop struct {
	States []uint32
	Back   int
}

// Set is a set of small numbers. It has one word for each 64 of them. The other set of AddAll, RemoveAll and Meets must be for the same numbers, or nil if it is empty.
type Set []uint64

// NewSet returns an empty set for the numbers below n.
func NewSet(n int) Set { return make(Set, (n+63)/64) }

func (s Set) Has(i int) bool { return s[i/64]&(1<<(i%64)) != 0 }
func (s Set) Add(i int)      { s[i/64] |= 1 << (i % 64) }

// AddAll adds the numbers of another set.
func (s Set) AddAll(o Set) {
	for i, w := range o {
		s[i] |= w
	}
}

// Remove takes a number away, and RemoveAll all those of another set.
func (s Set) Remove(i int) { s[i/64] &^= 1 << (i % 64) }

func (s Set) RemoveAll(o Set) {
	for i, w := range o {
		s[i] &^= w
	}
}

// Meets reports whether two sets have a number in common.
func (s Set) Meets(o Set) bool {
	for i, w := range o {
		if s[i]&w != 0 {
			return true
		}
	}
	return false
}

// AppendTo appends the bytes of the set to a key.
func (s Set) AppendTo(key []byte) []byte {
	for _, w := range s {
		key = binary.LittleEndian.AppendUint64(key, w)
	}
	return key
}

// IsEmpty reports whether no number is in the set.
func (s Set) IsEmpty() bool {
	for _, w := range s {
		if w != 0 {
			return false
		}
	}
	return true
}
