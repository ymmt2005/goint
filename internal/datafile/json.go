package datafile

import (
	"bytes"
	"encoding/json/jsontext"
	"fmt"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/exec"
	"github.com/ymmt2005/goint/internal/value"
)

// writer collects the text of a file. Its methods panic with a *value.Error if the format has no place for a value, and so does a set that is too large to list. They panic with a stopped if there is
// no time or no memory left. The method text turns both into errors.
type writer struct {
	// sample is how many random runs there were to choose from, or 0 if the histories are not random runs.
	sample int
	// lack says which pairs of facts the histories do not have, or is nil.
	lack *stepsError
	// stop returns an error if there is no time or no memory left.
	stop func() error
	// most is how many bytes the text can have, or 0.
	most uint64
	// done has the parts of the text before b, and size is how long they are.
	done [][]byte
	size uint64
	b    []byte
}

type stopped struct{ err error }

// partSize is the length of a part of the text, and so how often a writer looks whether it must stop.
const partSize = 1 << 16

// text returns what write has written. what is the name of that for messages.
func (w *writer) text(what string, write func()) (text []byte, err error) {
	defer func() {
		switch e := recover().(type) {
		case nil:
		case *value.Error:
			err = fmt.Errorf("goint cannot write %s: %s", what, e.Message)
		case stopped:
			err = e.err
		default:
			panic(e)
		}
	}()
	write()
	w.look()
	return bytes.Join(w.done, nil), nil
}

// look begins a new part.
func (w *writer) look() {
	w.done, w.size = append(w.done, w.b), w.size+uint64(len(w.b))
	if len(w.b) >= partSize {
		w.b = make([]byte, 0, partSize+partSize/4)
	} else {
		w.b = nil
	}
	if w.most > 0 && w.size > w.most {
		panic(stopped{&LimitError{Limit: check.HeapLimit}})
	}
	if err := w.stop(); err != nil {
		panic(stopped{err})
	}
}

func (w *writer) put(s string) {
	if w.b = append(w.b, s...); len(w.b) >= partSize {
		w.look()
	}
}

// add is put for a text that must not change any more.
func (w *writer) add(text []byte) {
	if len(text) < partSize {
		w.b = append(w.b, text...)
		return
	}
	w.look()
	w.b = text
	w.look()
}

// part returns the text of a value. what is the name of that for messages.
func (w *writer) part(what string, v value.Value) []byte {
	of := &writer{stop: w.stop, most: w.most}
	text, err := of.text(what, func() { of.value(v) })
	if err != nil {
		panic(stopped{err})
	}
	return text
}

// value writes a value on one line. manual/src/data-files.md has the rules.
func (w *writer) value(v value.Value) {
	switch v := v.(type) {
	case *value.Str:
		w.string(v.Text())
	case *value.List:
		w.list(v.Elems())
	case *value.Tuple:
		w.list(v.Elems())
	case value.Set:
		w.list(v.Finite().Elems())
	case *value.Record:
		w.put("{")
		for i, name := range v.Shape().Names() {
			w.key(i, name)
			w.value(v.Field(name))
		}
		w.put("}")
	case *value.Variant:
		if value.Equal(v.Value(), value.Unit) {
			w.string(v.Tag())
			return
		}
		w.put("{")
		w.key(0, v.Tag())
		w.value(v.Value())
		w.put("}")
	case *value.Map:
		w.put("{")
		for i, k := range v.Keys().Elems() {
			w.key(i, keyOf(k))
			w.value(v.Get(k))
		}
		w.put("}")
	default:
		// Quint writes integers and Booleans as JSON does.
		w.put(v.String())
	}
}

// keyOf returns a key of a map as text. All keys of a map have one type, so two of them never have the same text.
func keyOf(k value.Value) string {
	switch k := k.(type) {
	case *value.Str:
		return k.Text()
	case value.Int, *value.BigInt:
		return k.String()
	case *value.Variant:
		if value.Equal(k.Value(), value.Unit) {
			return k.Tag()
		}
	}
	value.Fail("", "a map has the key %v. The keys of an object in JSON are texts, so only a string, an integer or a variant without a value can be a key", k)
	panic("unreachable")
}

// step writes the first entry of a state: the action that leads there, its data, and what the code must say.
func (w *writer) step(c exec.Call) {
	w.key(0, stepKey)
	w.put("{")
	w.key(0, "action")
	w.string(c.Action)
	w.key(1, "with")
	w.put("{")
	for i, a := range c.Data {
		w.key(i, a.Name)
		w.add(w.part(fmt.Sprintf("the value %s of the action %s", a.Name, c.Action), a.Value))
	}
	w.put("}")
	if len(c.Refused) > 0 {
		w.key(1, "refused")
		w.put("[")
		for i, r := range c.Refused {
			if i > 0 {
				w.put(", ")
			}
			w.string(r)
		}
		w.put("]")
	}
	if c.Answer != nil {
		w.key(1, "answer")
		w.add(w.part("the answer of the action "+c.Action, c.Answer))
	}
	w.put("}")
}

func (w *writer) list(vs []value.Value) {
	w.put("[")
	for i, v := range vs {
		if i > 0 {
			w.put(", ")
		}
		w.value(v)
	}
	w.put("]")
}

// key writes the key of the entry i of an object.
func (w *writer) key(i int, key string) {
	if i > 0 {
		w.put(", ")
	}
	w.string(key)
	w.put(": ")
}

func (w *writer) string(s string) {
	var err error
	if w.b, err = jsontext.AppendQuote(w.b, s); err != nil {
		value.Fail("", "the string %q is no text in UTF-8", s)
	}
}

// lines is value with a line for each case of a table.
func (w *writer) lines(v value.Value) {
	begin, end := "{", "}"
	if cases, ok := table(v); ok {
		m, isMap := v.(*value.Map)
		if !isMap {
			begin, end = "[", "]"
		}
		w.put(begin)
		for i, c := range cases {
			if i > 0 {
				w.put(",")
			}
			w.put("\n")
			if isMap {
				w.key(0, keyOf(c))
				c = m.Get(c)
			}
			w.value(c)
		}
		w.put("\n" + end)
		return
	}
	names, vs := parts(v)
	if len(vs) == 0 {
		w.value(v)
		return
	}
	_, isTuple := v.(*value.Tuple)
	if isTuple {
		begin, end = "[", "]"
	}
	w.put(begin)
	for i, v := range vs {
		if i > 0 {
			w.put(",\n")
		}
		if !isTuple {
			w.key(0, names[i])
		}
		w.lines(v)
	}
	w.put(end)
}
