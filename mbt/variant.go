package mbt

import (
	"encoding/json/jsontext"
	"encoding/json/v2"
	"fmt"
	"strings"
)

// Variant is a value of a sum type as text, so that a test can compare it and use it as a key: the name, such as Idle, and in parentheses the JSON of the value that it carries, such as
// Holds([1,2]). There is no space in the JSON outside of strings, and the fields of a record are in alphabetical order.
type Variant string

// Name returns the name without the value.
func (v Variant) Name() string {
	name, _, _ := strings.Cut(string(v), "(")
	return name
}

// Decode sets to to the value that the variant carries. It is an error if there is none, or if the fields of a record and its struct differ, as for [Cases].
func (v Variant) Decode(to any) error {
	_, value, ok := strings.Cut(string(v), "(")
	value, closed := strings.CutSuffix(value, ")")
	if !ok || !closed {
		return fmt.Errorf("the variant %s has no value", v)
	}
	err := decode(jsontext.Value(value), to)
	if err == nil {
		err = complete(jsontext.Value(value), to)
	}
	if err != nil {
		return fmt.Errorf("the value of the variant %s: %w", v, err)
	}
	return nil
}

// UnmarshalJSON implements [json.Unmarshaler].
func (v *Variant) UnmarshalJSON(b []byte) error {
	switch jsontext.Value(b).Kind() {
	case '"':
		return json.Unmarshal(b, (*string)(v))
	case '{':
		var object map[string]jsontext.Value
		if err := json.Unmarshal(b, &object); err != nil {
			return err
		}
		if len(object) != 1 {
			break
		}
		for name, value := range object {
			if err := value.Compact(); err != nil {
				return err
			}
			*v = Variant(name + "(" + string(value) + ")")
		}
		return nil
	}
	return fmt.Errorf("%s is no value of a sum type", b)
}
