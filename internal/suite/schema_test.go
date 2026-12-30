package suite

import (
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/goccy/go-yaml"
)

const schemaFile = "../../goint.schema.json"

type object = map[string]any

func readSchema(t *testing.T) object {
	t.Helper()
	b, err := os.ReadFile(schemaFile)
	if err != nil {
		t.Fatal(err)
	}
	var root object
	if err := json.Unmarshal(b, &root); err != nil {
		t.Fatal(err)
	}
	return root
}

// matches says whether a value is right for a schema. It knows only the keywords that ours uses, and panics at another one.
func matches(root, schema object, v any) bool {
	length := func() int {
		if l, ok := v.([]any); ok {
			return len(l)
		}
		return -1
	}
	text, isText := v.(string)
	number, isNumber := v.(uint64)
	fields, isObject := v.(object)
	is := func(s any) bool { return matches(root, s.(object), v) }
	count := func(list any) (n int) {
		for _, s := range list.([]any) {
			if is(s) {
				n++
			}
		}
		return n
	}
	for keyword, arg := range schema {
		ok := true
		switch keyword {
		case "$schema", "$comment", "$defs", "title", "description", "deprecated":
		case "$ref":
			ok = is(root["$defs"].(object)[strings.TrimPrefix(arg.(string), "#/$defs/")])
		case "type":
			_, isBool := v.(bool)
			ok = map[string]bool{"object": isObject, "array": length() >= 0, "string": isText, "boolean": isBool, "integer": isNumber}[arg.(string)]
		case "required":
			for _, name := range arg.([]any) {
				_, has := fields[name.(string)]
				ok = ok && has
			}
		case "properties":
			for name, s := range arg.(object) {
				if f, has := fields[name]; has {
					ok = ok && matches(root, s.(object), f)
				}
			}
		case "additionalProperties":
			for name := range fields {
				_, known := schema["properties"].(object)[name]
				ok = ok && known
			}
		case "items":
			if length() >= 0 {
				ok = !slices.ContainsFunc(v.([]any), func(e any) bool { return !matches(root, arg.(object), e) })
			}
		case "minItems":
			ok = length() < 0 || length() >= int(arg.(float64))
		case "minLength":
			ok = !isText || len(text) >= int(arg.(float64))
		case "minimum":
			ok = !isNumber || number >= uint64(arg.(float64))
		case "pattern":
			ok = !isText || regexp.MustCompile(arg.(string)).MatchString(text)
		case "allOf":
			ok = count(arg) == len(arg.([]any))
		case "anyOf":
			ok = count(arg) > 0
		case "oneOf":
			ok = count(arg) == 1
		case "not":
			ok = !is(arg)
		default:
			panic("this test does not know the keyword " + keyword)
		}
		if !ok {
			return false
		}
	}
	return true
}

// TestSchema checks that the schema refuses the same files as the reader, but for what a schema cannot say.
func TestSchema(t *testing.T) {
	root := readSchema(t)
	valid := func(text string) bool {
		var v any
		if err := yaml.Unmarshal([]byte(text), &v); err != nil {
			t.Fatal(err)
		}
		return matches(root, root, v)
	}
	for _, text := range []string{good, goodModels, goodData} {
		if !valid(text) {
			t.Errorf("the schema refuses a right file:\n%s", text)
		}
	}
	for _, c := range mistakes {
		if c.want == "already defined" {
			// This is no YAML at all.
			continue
		}
		if got := valid(strings.Replace(good, c.old, c.new, 1)); got == c.schema {
			t.Errorf("%q instead of %q: the schema accepts it: %v", c.new, c.old, got)
		}
	}
	const example = "../../examples/oauth/goint.yaml"
	b, err := os.ReadFile(example)
	if err != nil {
		t.Fatal(err)
	}
	if !valid(string(b)) {
		t.Errorf("the schema refuses %s", example)
	}
	if _, err := Read(example); err != nil {
		t.Error(err)
	}
}

// TestSchemaKeys checks that the schema and the reader know the same keys, and that the schema explains each of them.
func TestSchemaKeys(t *testing.T) {
	root := readSchema(t)
	defs := root["$defs"].(object)
	mutant := defs["mutant"].(object)
	change := mutant["properties"].(object)["changes"].(object)["items"].(object)
	for _, c := range []struct {
		schema object
		typ    reflect.Type
	}{
		{root, reflect.TypeFor[Suite]()},
		{defs["model"].(object), reflect.TypeFor[Model]()},
		{mutant, reflect.TypeFor[Mutant]()},
		{change, reflect.TypeFor[Change]()},
		{defs["data"].(object), reflect.TypeFor[Data]()},
	} {
		var want []string
		for _, f := range reflect.VisibleFields(c.typ) {
			if name, _, _ := strings.Cut(f.Tag.Get("yaml"), ","); name != "" {
				want = append(want, name)
			}
		}
		slices.Sort(want)
		properties := c.schema["properties"].(object)
		if got := slices.Sorted(maps.Keys(properties)); !slices.Equal(got, want) {
			t.Errorf("%v: the schema has %v, and the reader %v", c.typ, got, want)
		}
		for name, p := range properties {
			s := p.(object)
			if ref, ok := s["$ref"].(string); ok && s["description"] == nil {
				s = defs[strings.TrimPrefix(ref, "#/$defs/")].(object)
			}
			if fmt.Sprint(s["description"]) == "<nil>" {
				t.Errorf("%v: %s has no description", c.typ, name)
			}
		}
	}
}
