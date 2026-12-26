package main

import "runtime/debug"

const (
	gigabyte = 1e9
	// defaultMemory is the same on all machines, so that a spec gives the same result on each. It is enough for ten million
	// states of a usual size.
	defaultMemory = 4 * gigabyte
)

// limitMemory makes the garbage collector keep the program below so many bytes, as long as it can. It returns how much may
// stay in use after a collection: with more, the collector would have to run all the time. The function that it returns ends
// this.
func limitMemory(n float64) (heap uint64, end func()) {
	if n == 0 {
		return 0, func() {}
	}
	limit := max(1, int64(n))
	before := debug.SetMemoryLimit(limit)
	return uint64(max(1, limit/5*4)), func() { debug.SetMemoryLimit(before) }
}
