package exec

import (
	"iter"
	mathbits "math/bits"
	"slices"
)

// bits is a set of small numbers. Its methods return a new one.
type bits []uint64

func (b bits) empty() bool { return !slices.ContainsFunc(b, func(w uint64) bool { return w != 0 }) }

func (b bits) union(c bits) bits {
	if c.empty() {
		return b
	}
	if b.empty() {
		return c
	}
	if len(b) < len(c) {
		b, c = c, b
	}
	b = slices.Clone(b)
	for i, w := range c {
		b[i] |= w
	}
	return b
}

func (b bits) with(n int) bits {
	c := make(bits, max(len(b), n/64+1))
	copy(c, b)
	c[n/64] |= 1 << (n % 64)
	return c
}

func (b bits) without(ns ...int) bits {
	b = slices.Clone(b)
	for _, n := range ns {
		if n/64 < len(b) {
			b[n/64] &^= 1 << (n % 64)
		}
	}
	return b
}

func (b bits) all() iter.Seq[int] {
	return func(yield func(int) bool) {
		for i, w := range b {
			for ; w != 0; w &= w - 1 {
				if !yield(64*i + mathbits.TrailingZeros64(w)) {
					return
				}
			}
		}
	}
}
