package main

import "runtime/debug"

const (
	gigabyte = 1e9
	// defaultMemory is the same on all machines, so that a spec gives the same result on each. It is enough for a hundred
	// million states if the variables have few different values.
	defaultMemory = 4 * gigabyte
)

// limitMemory makes the garbage collector keep the program below so many bytes, as long as it can. It returns how much may
// stay in use after a collection: with more, the collector would have to run all the time. The function that it returns ends
// this. Both are well below n, since the program goes on to allocate while the collector runs.
func limitMemory(n float64) (heap uint64, end func()) {
	if n == 0 {
		return 0, func() {}
	}
	before := debug.SetMemoryLimit(max(1, int64(n*0.85)))
	return uint64(max(1, n*0.7)), func() { debug.SetMemoryLimit(before) }
}
