package search

// list is a list that can become very long. It has blocks of a fixed size, so it never copies them, and never needs a large block of memory.
type list[T any] struct{ blocks [][]T }

// inBlock is how many elements a block has. It is a power of 2.
const inBlock = 1 << 12

func (l *list[T]) len() int {
	last := len(l.blocks) - 1
	if last < 0 {
		return 0
	}
	return last*inBlock + len(l.blocks[last])
}

func (l *list[T]) at(i int) *T { return &l.blocks[i/inBlock][i%inBlock] }

func (l *list[T]) add(x T) {
	last := len(l.blocks) - 1
	if last < 0 || len(l.blocks[last]) == inBlock {
		if last++; last < cap(l.blocks) {
			// There can be a block that drop has left.
			l.blocks = l.blocks[:last+1]
			l.blocks[last] = l.blocks[last][:0]
		} else {
			l.blocks = append(l.blocks, nil)
		}
	}
	l.blocks[last] = append(l.blocks[last], x)
}

// drop removes the last element.
func (l *list[T]) drop() {
	last := len(l.blocks) - 1
	if l.blocks[last] = l.blocks[last][:len(l.blocks[last])-1]; len(l.blocks[last]) == 0 {
		l.blocks = l.blocks[:last]
	}
}
