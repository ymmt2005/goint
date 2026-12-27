package value

import (
	"math/big"
	"slices"
)

// Choice picks random elements of sets, for a nondet in quint test and quint run. This is the rule, which is that of Quint:
//
//   - The first element is random, and each one is as likely as the others. For all integers and all natural numbers, it is a random number of 256 bits.
//   - The parts of the set are the sets of a tuples(A, B), the set of values of a setOfMaps, and for any other set the set itself. A setOfMaps without keys has no parts.
//   - If each part has fewer than 100 elements, all other elements follow, each of them once, until the caller takes one. Otherwise, there is only the first one.
//
// So tuples(1.to(50), 1.to(50)) gives all its 2,500 elements, and 1.to(100) gives one.
//
// An element is made of numbers, one or more for each part. That makes it possible to go through a set that is too large to list.
type Choice struct {
	// random returns 64 random bits.
	random func() uint64

	set Set
	// pos has the numbers of the element, first those of the first one, and size how many possible values each has.
	pos, first, size []uint64
	// at is the number that the element needs next, or -1 if they are random.
	at int
	// large says that a number has too many possible values.
	large bool
	// tries is how many elements there were.
	tries int
}

// fewValues is the limit of Quint for trying all elements. As in Quint, their number has no limit, so a caller must be able to stop.
const fewValues = 100

// NewChoice returns the choice of an element of a set. The set must not be empty.
func NewChoice(s Set, random func() uint64) *Choice { return &Choice{random: random, set: s} }

// Reset makes a choice from another set, to use the memory again.
func (c *Choice) Reset(s Set) {
	*c = Choice{random: c.random, set: s, pos: c.pos[:0], size: c.size[:0], first: c.first[:0]}
}

// IsEmpty reports whether a set has no elements.
func IsEmpty(s Set) bool { return isEmpty(s) }

// Next returns the first element, which is random, and then the others. It returns false after the last one, or if the set is too large
// to try more than one.
func (c *Choice) Next() (Value, bool) {
	c.tries++
	if c.tries == 1 {
		c.at = -1
		return c.set.pick(c), true
	}
	if c.large {
		return nil, false
	}
	if c.tries == 2 {
		c.first = append(c.first, c.pos...)
	}
	for i := len(c.pos) - 1; i >= 0; i-- {
		if c.pos[i]++; c.pos[i] < c.size[i] {
			break
		}
		c.pos[i] = 0
	}
	if slices.Equal(c.pos, c.first) {
		return nil, false
	}
	c.at = 0
	return c.set.pick(c), true
}

// below returns a number from 0 to n-1. n = 0 stands for 2^64.
func (c *Choice) below(n uint64) uint64 {
	if c.at >= 0 {
		c.at++
		return c.pos[c.at-1]
	}
	x := c.random()
	if n != 0 {
		// Numbers from the incomplete last part would make the small results more likely.
		for rest := -n % n; x < rest; {
			x = c.random()
		}
		x %= n
	}
	c.large = c.large || n == 0 || n >= fewValues
	if !c.large {
		c.pos, c.size = append(c.pos, x), append(c.size, n)
	}
	return x
}

// part notes the size of a set that has a part of the element. A set of maps or of tuples needs several numbers, and each of them can be
// small although the set is large.
func (c *Choice) part(s Set) {
	if !c.large {
		_, few := s.atMost(fewValues - 1)
		c.large = !few
	}
}

func (s *FiniteSet) pick(c *Choice) Value { return s.elems[c.below(uint64(len(s.elems)))] }

func (s *interval) pick(c *Choice) Value {
	return Int(uint64(s.first) + c.below(uint64(s.last)-uint64(s.first)+1))
}

// pick returns a number with 256 bits, as Quint does.
func (s *infinite) pick(c *Choice) Value {
	x := new(big.Int)
	for range 4 {
		x.Lsh(x, 64).Or(x, new(big.Int).SetUint64(c.below(0)))
	}
	x.Sub(x, new(big.Int).Lsh(big.NewInt(1), 255))
	if s.min != nil {
		x.Abs(x)
	}
	return FromBig(x)
}

func (s *powerset) pick(c *Choice) Value {
	var elems []Value
	for part := range slices.Chunk(s.of.elems, 64) {
		bits := c.below(1 << len(part))
		for i, e := range part {
			if bits>>i&1 == 1 {
				elems = append(elems, e)
			}
		}
	}
	return sortedSet(elems)
}

func (s *product) pick(c *Choice) Value {
	elems := make([]Value, len(s.of))
	for i, of := range s.of {
		c.part(of)
		elems[i] = of.pick(c)
	}
	return NewTuple(elems...)
}

func (s *mapSet) pick(c *Choice) Value {
	vals := make([]Value, len(s.from.elems))
	if len(vals) > 0 {
		c.part(s.to)
	}
	for i := range vals {
		vals[i] = s.to.pick(c)
	}
	return NewMap(slices.Clone(s.from.elems), vals)
}
