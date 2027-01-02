// Package itf writes traces in the Informal Trace Format of Apalache, which other tools can read: https://apalache-mc.org/docs/adr/015adr-trace.html
package itf

import (
	"encoding/json/jsontext"
	"encoding/json/v2"
	"fmt"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/value"
)

type object = map[string]any

// Marshal returns a trace as quint run writes it, but without the time. So the same trace gives the same text. source is the path of the spec, and status says how the trace ends.
func Marshal(source, status string, t *check.Trace) ([]byte, error) {
	states := []object{}
	for i, s := range t.States {
		state := object{"#meta": object{"index": i}}
		for j, v := range s {
			// A run may leave out a variable.
			if v != nil {
				state[t.Vars[j]] = tree(v)
			}
		}
		states = append(states, state)
	}
	trace := object{
		"#meta": object{
			"format": "ITF", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html",
			"description": "Created by goint", "source": source, "status": status,
		},
		"vars": t.Vars, "states": states,
	}
	if t.Loop != nil {
		trace["loop"] = t.Loop.Back
	}
	b, err := json.Marshal(trace, json.Deterministic(true), jsontext.WithIndent(" "))
	if err != nil {
		// This can only be a string that is no text in UTF-8.
		return nil, fmt.Errorf("a trace in the format ITF: %w", err)
	}
	return append(b, '\n'), nil
}

// Value returns a value as it is in a trace.
func Value(v value.Value) ([]byte, error) {
	b, err := json.Marshal(tree(v), json.Deterministic(true))
	if err != nil {
		// This can only be a string that is no text in UTF-8.
		return nil, fmt.Errorf("a value in the format ITF: %w", err)
	}
	return b, nil
}

// tree returns a value as the JSON package writes it.
func tree(v value.Value) any {
	switch v := v.(type) {
	case value.Bool:
		return bool(v)
	case *value.Str:
		return v.Text()
	case value.Int, *value.BigInt:
		return object{"#bigint": v.String()}
	case *value.List:
		return trees(v.Elems())
	case *value.Tuple:
		return object{"#tup": trees(v.Elems())}
	case *value.FiniteSet:
		return object{"#set": trees(v.Elems())}
	case *value.Map:
		entries := []any{}
		for _, k := range v.Keys().Elems() {
			entries = append(entries, []any{tree(k), tree(v.Get(k))})
		}
		return object{"#map": entries}
	case *value.Record:
		out := object{}
		for _, n := range v.Shape().Names() {
			out[n] = tree(v.Field(n))
		}
		return out
	case *value.Variant:
		return object{"tag": v.Tag(), "value": tree(v.Value())}
	}
	// This is a set that is infinite, or a large one that value.Settle left as it was.
	return object{"#unserializable": v.String()}
}

func trees(vs []value.Value) []any {
	out := []any{}
	for _, v := range vs {
		out = append(out, tree(v))
	}
	return out
}
