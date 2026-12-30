package search

// wantSet is a set of wants that is cheap to empty, but takes space for all terms.
type wantSet struct {
	// at has the number of the last emptying before a want came in, by its place. 0 is for one that is not in the set.
	at      []uint64
	emptied uint64
}

func (s *wantSet) empty() { s.emptied++ }

func (s *wantSet) now() uint64 { return s.emptied + 1 }

func (s *wantSet) place(w want) int {
	if w.value {
		return 2*int(w.term) + 1
	}
	return 2 * int(w.term)
}

func (s *wantSet) has(w want) bool {
	i := s.place(w)
	return i < len(s.at) && s.at[i] == s.now()
}

// add reports whether w is new.
func (s *wantSet) add(w want) bool {
	i := s.place(w)
	if i >= len(s.at) {
		s.at = append(s.at, make([]uint64, i+1-len(s.at))...)
	}
	if s.at[i] == s.now() {
		return false
	}
	s.at[i] = s.now()
	return true
}

// addTerm is add for a set of terms.
func (s *wantSet) addTerm(i id) bool { return s.add(want{i, true}) }

func (s *wantSet) remove(w want) {
	if s.has(w) {
		s.at[s.place(w)] = 0
	}
}

// fill makes this the set of some wants.
func (s *wantSet) fill(all []want) {
	s.empty()
	for _, w := range all {
		s.add(w)
	}
}
