package exec

import (
	"github.com/ymmt2005/goint/internal/value"
)

// memoWeight is the weight from which a definition is worth a memo. Only tests change it.
var memoWeight = 16

// memoMask is a mask for the hashes. Only tests change it, to get collisions.
var memoMask = ^uint64(0)

const (
	// memoSize is the number of results that a memo keeps. It is a power of 2.
	memoSize = 1 << 11
	// memoTrial is after how many calls a memo that rarely helps is given up.
	memoTrial = 1 << 13
)

// memo keeps results of a pure definition, by its arguments. Specs have their logic in
// such definitions, and the search calls them with the same arguments again and again.
// Each argument has its hash already, so a look into the memo is cheap.
type memo struct {
	hashes []uint64
	// args has the arguments of each result, one after another.
	args        []value.Value
	results     []value.Value
	calls, hits int
	off         bool
}

// memoized is a call that looks into the memo first. With watch, its arguments are in the last note, for a mistake in the body.
func memoized(d *function, args []expr, watch bool) expr {
	n := len(args)
	return func(w *Worker, f frame) value.Value {
		sp := w.sp
		g := w.push(d.slots)
		m := &w.memos[d.index]
		plain := !m.off
		h := uint64(n)
		for i, a := range args {
			var v value.Value
			if watch {
				v = w.argue(d.Params[i].Name, a, f)
			} else {
				v = a(w, f)
			}
			g[d.params[i]] = v
			if !plain {
				continue
			}
			switch v := v.(type) {
			case value.Set:
				// The hash of a set needs its elements.
				if _, ok := v.(*value.FiniteSet); !ok {
					plain = false
					continue
				}
				h = value.Mix(h, v.Hash())
			default:
				h = value.Mix(h, v.Hash())
			}
		}
		if !plain {
			// The result must be the same as with a memo, also if it is a set that is too large to list.
			v := w.m.settle(d.value.run(w, g))
			w.sp = sp
			return v
		}
		if m.hashes == nil {
			m.hashes = make([]uint64, memoSize)
			m.args = make([]value.Value, memoSize*n)
			m.results = make([]value.Value, memoSize)
		}
		h &= memoMask
		at := int(h % memoSize)
		key := m.args[at*n : (at+1)*n]
		m.calls++
		if m.results[at] != nil && m.hashes[at] == h && same(key, g, d.params) {
			m.hits++
			w.sp = sp
			return m.results[at]
		}
		if m.calls >= memoTrial {
			if m.hits < m.calls/4 {
				*m = memo{off: true}
			} else {
				m.calls, m.hits = 0, 0
			}
		}
		// The body may use the slots of its parameters again, but it never sets them.
		touches := w.touches
		v := w.m.settle(d.value.run(w, g))
		w.mustNotTouch(touches)
		if !m.off {
			for i, p := range d.params {
				key[i] = g[p]
			}
			m.hashes[at], m.results[at] = h, v
		}
		w.sp = sp
		return v
	}
}

func same(key []value.Value, g frame, params []int) bool {
	for i, p := range params {
		if !value.Equal(key[i], g[p]) {
			return false
		}
	}
	return true
}
