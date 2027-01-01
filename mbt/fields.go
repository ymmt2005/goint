package mbt

import (
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"maps"
	"reflect"
	"slices"
)

// decodeAll sets what a pointer leads to, and returns an error if a field of it got nothing.
func decodeAll(data jsontext.Value, to any) error {
	if err := decode(data, to); err != nil {
		return err
	}
	return complete(data, to)
}

// decodeNew is decodeAll for a value that may have something of an earlier one in it.
func decodeNew(data jsontext.Value, to any) error {
	if p := reflect.ValueOf(to); p.Kind() == reflect.Pointer && !p.IsNil() {
		p.Elem().SetZero()
	}
	return decodeAll(data, to)
}

// complete returns an error if a field of a Go value got nothing from the data that the value is from. The JSON package does not say it, but it writes each field that it knows. So a key that it writes
// and the data does not have is such a field.
func complete(data jsontext.Value, v any) error {
	written, err := json.Marshal(v, json.WithMarshalers(opaque))
	if err != nil {
		return err
	}
	var from, to any
	if err := json.Unmarshal(data, &from); err != nil {
		return err
	}
	if err := json.Unmarshal(written, &to); err != nil {
		return err
	}
	return lacking("", from, to)
}

// opaque writes null for a value that decodes itself, since only its method knows what it needs.
var opaque = json.JoinMarshalers(json.MarshalToFunc(null[json.Unmarshaler]), json.MarshalToFunc(null[json.UnmarshalerFrom]))

func null[T any](enc *jsontext.Encoder, _ T) error {
	if kind, n := enc.StackIndex(enc.StackDepth()); kind == '{' && n%2 == 0 {
		// null cannot be a key. So the type of a key has to encode itself as it decodes itself.
		return errors.ErrUnsupported
	}
	return enc.WriteToken(jsontext.Null)
}

// lacking returns an error for the first object at which to has a key that from has not. at is its path.
func lacking(at string, from, to any) error {
	switch to := to.(type) {
	case map[string]any:
		from, ok := from.(map[string]any)
		if !ok {
			return nil
		}
		for _, key := range slices.Sorted(maps.Keys(to)) {
			value, ok := from[key]
			if !ok {
				return fmt.Errorf("the type has a field for %s/%s, and the spec has nothing there. If that is right, give the field the option omitzero", at, key)
			}
			if err := lacking(at+"/"+key, value, to[key]); err != nil {
				return err
			}
		}
	case []any:
		from, _ := from.([]any)
		for i := range min(len(from), len(to)) {
			if err := lacking(fmt.Sprintf("%s/%d", at, i), from[i], to[i]); err != nil {
				return err
			}
		}
	}
	return nil
}
