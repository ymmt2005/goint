package check

import "math/bits"

// filter tells for most keys that a run does not have that it does not have them. This takes much less time than to decode a block, and a search with many
// small levels looks for a few new rows in all older runs at each level.
//
// It is a Bloom filter: each row of the run sets a few bits. If one of the bits of a key is not set, the key is none of these rows. If all of them are set, this
// says nothing, and the table looks into the run. So a filter can cost time, but never a state.
type filter struct {
	// shape is that of the keys. The same rows have other keys in another shape.
	shape *shape
	words []uint64
}

// filterBits is how many bits a filter has for each row. Then, it is wrong for about one key in a hundred.
const filterBits = 12

func newFilter(w *tool, s *shape, r *run) *filter {
	f := &filter{s, make([]uint64, r.n*filterBits/64+1)}
	for _, p := range r.pieces {
		w.each(s, p, func(key []uint64, _ uint32) {
			word, set := f.place(key)
			*word |= set
		})
	}
	return f
}

// place returns the bits of a key, which are all in one word. value.Mix would be wrong a few times as often for some regular rows.
func (f *filter) place(key []uint64) (word *uint64, set uint64) {
	h := uint64(0x9e3779b97f4a7c15)
	for _, w := range key {
		hi, lo := bits.Mul64(h^w, 0xd6e8feb86659fd93)
		h = hi ^ lo ^ 0xa0761d6478bd642f
	}
	hi, lo := bits.Mul64(h, 0xe7037ed1a0b428db)
	h = hi ^ lo
	at, _ := bits.Mul64(h, uint64(len(f.words)))
	return &f.words[at], 1<<(h&63) | 1<<(h>>6&63) | 1<<(h>>12&63) | 1<<(h>>18&63)
}

// lacks returns true only if the run does not have the key. f can be nil.
func (f *filter) lacks(s *shape, key []uint64) bool {
	if f == nil || f.shape != s {
		return false
	}
	w, set := f.place(key)
	return *w&set != set
}

// filters makes a filter for each run of which flushes have read about twice as many blocks as it has. The number of new rows would not tell this: they often are
// next to each other, or behind all older ones, as with a clock. Then a flush reads only a few blocks, however many rows it has, and a filter would not pay.
func (t *table) filters(runs []*run) {
	var pay []*run
	for _, r := range runs {
		if r.filter != nil && r.filter.shape != t.shape {
			// A variable can get wider many times. So the run has to show again that it is read often.
			r.filter = nil
			r.decoded.Store(0)
		}
		if r.filter == nil && r.decoded.Load() >= int64(2*(r.n/blockRows+1)) {
			pay = append(pay, r)
		}
	}
	parallel(len(pay), t.toolsFor(len(pay)), func(w *tool, i int) { pay[i].filter = newFilter(w, t.shape, pay[i]) })
}
