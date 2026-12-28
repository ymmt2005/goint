package check

import (
	"cmp"
	"math/bits"
	"math/rand/v2"
	"slices"
	"sort"
)

// shape says how a row becomes a key: some words that have only as many bits for each number
// as it needs. A table has such keys for all variables, or for some of them, which are its
// columns. Keys are sorted like the rows would be if their variables were in the order of the
// columns. This does not depend on the widths.
type shape struct {
	// columns has the variables, and widths the bits of every variable.
	columns []int
	widths  []uint8
	fields  []field
	// columnOf says for each bit of a key, from the highest one of the first word on, which
	// column it belongs to.
	columnOf []int
	// words is the length of a key.
	words int
}

// field is a part of a word. A number is never in two words.
type field struct {
	word         int
	shift, width uint8
}

// of returns the number in a key.
func (f field) of(key []uint64) uint32 { return uint32(key[f.word] >> f.shift & (1<<f.width - 1)) }

func newShape(columns []int, widths []uint8) *shape {
	s := &shape{columns: columns, widths: widths, words: 1}
	free := uint8(64)
	for i, v := range columns {
		w := widths[v]
		if w > free {
			s.words++
			free = 64
		}
		free -= w
		s.fields = append(s.fields, field{s.words - 1, free, w})
		s.columnOf = append(s.columnOf, make([]int, s.words*64-int(free)-len(s.columnOf))...)
		for b := range w {
			s.columnOf[len(s.columnOf)-1-int(b)] = i
		}
	}
	return s
}

// wider returns a shape with the same columns that a row fits, with all bits that this one has.
func (s *shape) wider(row []uint32) *shape {
	widths := slices.Clone(s.widths)
	for _, v := range s.columns {
		widths[v] = max(widths[v], uint8(bits.Len32(row[v])))
	}
	return newShape(s.columns, widths)
}

// better returns the columns in the order that makes the smallest tries: the narrow ones come
// first, since many keys have the same number there.
func (s *shape) better() []int {
	columns := slices.Clone(s.columns)
	slices.SortStableFunc(columns, func(a, b int) int { return cmp.Compare(s.widths[a], s.widths[b]) })
	return columns
}

// fits reports whether each number has enough bits.
func (s *shape) fits(row []uint32) bool {
	for _, v := range s.columns {
		if bits.Len32(row[v]) > int(s.widths[v]) {
			return false
		}
	}
	return true
}

// pack sets key to that of a row that fits.
func (s *shape) pack(key []uint64, row []uint32) {
	clear(key)
	for i, f := range s.fields {
		key[f.word] |= uint64(row[s.columns[i]]) << f.shift
	}
}

// unpack sets the columns in a row.
func (s *shape) unpack(row []uint32, key []uint64) {
	for i, f := range s.fields {
		row[s.columns[i]] = f.of(key)
	}
}

// repack returns keys of another shape with the same variables as keys of this one.
func (s *shape) repack(from *shape, keys []uint64) []uint64 {
	row := make([]uint32, len(s.widths))
	out := make([]uint64, len(keys)/from.words*s.words)
	for i := range len(keys) / from.words {
		from.unpack(row, keys[i*from.words:(i+1)*from.words])
		s.pack(out[i*s.words:(i+1)*s.words], row)
	}
	return out
}

// compareKeys is slices.Compare for keys of the same length, and quicker.
func compareKeys(a, b []uint64) int {
	for i, x := range a {
		if y := b[i]; x != y {
			if x < y {
				return -1
			}
			return 1
		}
	}
	return 0
}

// firstNotLess returns where the first one of some sorted keys starts that is not less than a key.
func firstNotLess(keys []uint64, key []uint64) int {
	k := len(key)
	return k * sort.Search(len(keys)/k, func(i int) bool { return compareKeys(keys[i*k:(i+1)*k], key) >= 0 })
}

// sortKeys sorts keys with so many words, and returns them without those that are there twice.
func sortKeys(keys []uint64, words int) []uint64 {
	if words == 1 {
		slices.Sort(keys)
		return slices.Compact(keys)
	}
	sortFrom(keys, words, 0)
	kept := 0
	for at := 0; at < len(keys); at += words {
		if kept == 0 || compareKeys(keys[at:at+words], keys[kept-words:kept]) != 0 {
			copy(keys[kept:], keys[at:at+words])
			kept += words
		}
	}
	return keys[:kept]
}

// sortFrom sorts keys that have the words before word in common. It is a quicksort that looks
// at one word at a time.
func sortFrom(keys []uint64, words, word int) {
	swap := func(i, j int) {
		for w := range words {
			keys[i+w], keys[j+w] = keys[j+w], keys[i+w]
		}
	}
	for word < words {
		n := len(keys) / words
		if n <= 12 {
			for i := words; i < len(keys); i += words {
				for j := i; j > 0 && compareKeys(keys[j+word:j+words], keys[j-words+word:j]) < 0; j -= words {
					swap(j, j-words)
				}
			}
			return
		}
		at := func() uint64 { return keys[rand.IntN(n)*words+word] }
		a, b, c := at(), at(), at()
		pivot := max(min(a, b), min(max(a, b), c))
		// Those from 0 to less are less than the pivot, those from there to i the same, and those from more on greater.
		less, i, more := 0, 0, len(keys)
		for i < more {
			switch x := keys[i+word]; {
			case x < pivot:
				if less != i {
					swap(less, i)
				}
				less += words
				i += words
			case x > pivot:
				more -= words
				swap(i, more)
			default:
				i += words
			}
		}
		sortFrom(keys[:less], words, word)
		sortFrom(keys[more:], words, word)
		keys = keys[less:more]
		word++
	}
}

// A block has up to blockRows sorted keys as a trie: the nodes of one column after another, and
// within a column in the order of the keys. A node is a number, and a bit that says whether it
// is the last child of its parent. This is a level-order unary degree sequence (LOUDS), and
// nothing else is necessary to read the trie from the start. As keys have most of their first
// numbers in common, there are few nodes besides those of the last column.
//
// There is no way to jump to a key. Reading a small block is quick enough.
//
// Before the nodes, a block has a tag for each key, and it says for each column what the least
// number is and how many bits the others need. If all are the same, the column has no nodes.
const (
	blockBits = 8
	blockRows = 1 << blockBits
)

// sorted has sorted keys in blocks. It never changes, but for the shape of firsts.
type sorted struct {
	n int
	// data has the blocks. Block i starts at starts[i]. firsts has its first key, in the shape of
	// the table.
	data, firsts []uint64
	starts       []int
	words        int
}

func (s *sorted) blocks() int { return len(s.starts) }

func (s *sorted) first(block int) []uint64 { return s.firsts[block*s.words : (block+1)*s.words] }

func (s *sorted) size(block int) int { return min(blockRows, s.n-block*blockRows) }

// lenBits is how many bits the length of a number has.
const lenBits = 6

// sorter makes a sorted. Its memory is for one after another.
type sorter struct {
	shape *shape
	out   *sorted
	// data, firsts and starts are those of out so far.
	data, firsts []uint64
	starts       []int
	// keys and tags are those that are not in a block yet.
	keys []uint64
	tags []uint32
	// column says for each key which is the first one with another number than in the key before.
	column []int
	used   uint
}

func (w *sorter) start(s *shape) {
	w.shape, w.out, w.keys, w.tags = s, &sorted{words: s.words}, w.keys[:0], w.tags[:0]
	w.data, w.firsts, w.starts = w.data[:0], w.firsts[:0], w.starts[:0]
}

// add adds a key that is greater than those before.
func (w *sorter) add(key []uint64, tag uint32) {
	w.keys, w.tags = append(w.keys, key...), append(w.tags, tag)
	if len(w.tags) == blockRows {
		w.block()
	}
}

// end returns the sorted, or nil if it has no keys.
func (w *sorter) end() *sorted {
	if len(w.tags) > 0 {
		w.block()
	}
	out := w.out
	w.out = nil
	if out.n == 0 {
		return nil
	}
	out.data, out.firsts, out.starts = tight(w.data), tight(w.firsts), tight(w.starts)
	return out
}

// tight returns a copy without room for more, since that would stay in memory as long as the rest.
func tight[T any](s []T) []T { return append(make([]T, 0, len(s)), s...) }

// put writes some bits, up to 64.
func (w *sorter) put(v uint64, n uint) {
	if w.used == 64 {
		w.data, w.used = append(w.data, 0), 0
	}
	w.data[len(w.data)-1] |= v << w.used
	if rest := 64 - w.used; n > rest {
		w.data, w.used = append(w.data, v>>rest), n-rest
	} else {
		w.used += n
	}
}

// putRange writes what a block says about some numbers, and returns the width.
func (w *sorter) putRange(least, most uint32) uint {
	n, width := uint(bits.Len32(least)), uint(bits.Len32(most-least))
	w.put(uint64(n), lenBits)
	w.put(uint64(least), n)
	w.put(uint64(width), lenBits)
	return width
}

func (w *sorter) block() {
	k := w.shape.words
	w.starts = append(w.starts, len(w.data))
	w.firsts = append(w.firsts, w.keys[:k]...)
	w.out.n += len(w.tags)
	w.used = 64

	least, most := slices.Min(w.tags), slices.Max(w.tags)
	if width := w.putRange(least, most); width > 0 {
		for _, t := range w.tags {
			w.put(uint64(t-least), width)
		}
	}

	w.column = append(w.column[:0], 0)
	for at := k; at < len(w.keys); at += k {
		for i := range k {
			if x := w.keys[at+i] ^ w.keys[at-k+i]; x != 0 {
				w.column = append(w.column, w.shape.columnOf[i*64+bits.LeadingZeros64(x)])
				break
			}
		}
	}
	for c, f := range w.shape.fields {
		number := func(i int) uint32 { return f.of(w.keys[i*k:]) }
		least, most := number(0), number(0)
		for i, first := range w.column {
			if int(first) <= c {
				n := number(i)
				least, most = min(least, n), max(most, n)
			}
		}
		width := w.putRange(least, most)
		if width == 0 {
			continue
		}
		at := 0
		for i := 1; i < len(w.column); i++ {
			if int(w.column[i]) > c {
				continue
			}
			last := uint64(0)
			if int(w.column[i]) < c {
				last = 1
			}
			w.put(uint64(number(at)-least)<<1|last, width+1)
			at = i
		}
		w.put(uint64(number(at)-least)<<1|1, width+1)
	}
	w.keys, w.tags = w.keys[:0], w.tags[:0]
}

// reader reads blocks. What it returns is valid until it reads the next one.
type reader struct {
	keys, parents []uint64
	tags          []uint32
	// These are what it has read.
	shape *shape
	from  *sorted
	block int
	// data is the block from the word that has the next bit, and used says how many bits of it were read.
	data []uint64
	used uint
	// decoded is how many blocks it has read, for tests.
	decoded int
}

// get reads up to 64 bits.
func (r *reader) get(n uint) uint64 {
	v := r.data[0] >> r.used
	if r.used += n; r.used >= 64 {
		r.used -= 64
		r.data = r.data[1:]
		if r.used > 0 {
			v |= r.data[0] << (n - r.used)
		}
	}
	return v & (1<<n - 1)
}

func (r *reader) getRange() (least uint64, width uint) {
	least = r.get(uint(r.get(lenBits)))
	return least, uint(r.get(lenBits))
}

// read returns the keys of a block in the shape s, which has the columns that they were written with.
func (r *reader) read(s *shape, from *sorted, block int) (keys []uint64, tags []uint32) {
	if r.from == from && r.block == block && r.shape == s {
		return r.keys, r.tags
	}
	r.shape, r.from, r.block = s, from, block
	r.decoded++
	r.data, r.used = from.data[from.starts[block]:], 0
	least, width := r.getRange()
	r.tags = r.tags[:0]
	for range from.size(block) {
		t := least
		if width > 0 {
			t += r.get(width)
		}
		r.tags = append(r.tags, uint32(t))
	}
	k := s.words
	r.keys = append(r.keys[:0], make([]uint64, k)...)
	for _, f := range s.fields {
		least, width := r.getRange()
		if width == 0 {
			if least > 0 {
				for i := f.word; i < len(r.keys); i += k {
					r.keys[i] |= least << f.shift
				}
			}
			continue
		}
		r.keys, r.parents = r.parents[:0], r.keys
		for p := 0; p < len(r.parents); p += k {
			for last := false; !last; {
				v := r.get(width + 1)
				last = v&1 == 1
				i := len(r.keys)
				r.keys = append(r.keys, r.parents[p:p+k]...)
				r.keys[i+f.word] |= (least + v>>1) << f.shift
			}
		}
	}
	r.data = nil
	return r.keys, r.tags
}
