package datafile

import (
	"bytes"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/compile"
	"github.com/ymmt2005/goint/internal/specgen"
	"github.com/ymmt2005/goint/internal/value"
)

// kinds are values of each kind, with their JSON. In the spec, %s stands for another one.
var kinds = []struct{ quint, json string }{
	{`true`, `true`},
	{`0 - 7`, `-7`},
	{`2^70`, `1180591620717411303424`},
	{`"a \ / <&>"`, `"a \\ / <&>"`},
	{`""`, `""`},
	{`Set()`, `[]`},
	{`Set(10, 2, 0 - 1)`, `[-1, 2, 10]`},
	{`Set(%s)`, `[%s]`},
	{`[]`, `[]`},
	{`[3, 1, 3]`, `[3, 1, 3]`},
	{`[%[1]s, %[1]s]`, `[%[1]s, %[1]s]`},
	{`(%s, 1)`, `[%s, 1]`},
	{`{ z: 1, a: %s }`, `{"a": %s, "z": 1}`},
	{`Plain`, `"Plain"`},
	{`Num(5)`, `{"Num": 5}`},
	{`Many([1, 2])`, `{"Many": [1, 2]}`},
	{`Both({ b: Small, a: "x" })`, `{"Both": {"a": "x", "b": "Small"}}`},
	{`Map()`, `{}`},
	{`Map("k" -> %s, "" -> %[1]s)`, `{"": %s, "k": %[1]s}`},
	{`Map(10 -> %s, 2 -> %[1]s, 0 - 1 -> %[1]s)`, `{"-1": %s, "2": %[1]s, "10": %[1]s}`},
	{`Map(Plain -> %s)`, `{"Plain": %s}`},
	{`1.to(3)`, `[1, 2, 3]`},
	{`Set(1, 2).powerset()`, `[[], [1], [2], [1, 2]]`},
	{`tuples(Set(1, 2), Set(true))`, `[[1, true], [2, true]]`},
	{`Set("a").setOfMaps(Set(1, 2))`, `[{"a": 1}, {"a": 2}]`},
	{`Set(1).setOfMaps(Set(%s))`, `[{"1": %s}]`},
}

func fill(form, with string) string {
	if !strings.Contains(form, "%") {
		return form
	}
	return fmt.Sprintf(form, with)
}

func compact(t *testing.T, b []byte) string {
	t.Helper()
	v := jsontext.Value(b)
	if err := v.Compact(); err != nil {
		t.Fatalf("%v: %s", err, b)
	}
	return string(v)
}

// TestValues writes each kind of value in each other kind.
func TestValues(t *testing.T) {
	n := 0
	for _, outer := range kinds {
		for _, inner := range kinds {
			if !strings.Contains(outer.quint, "%") && inner != kinds[0] {
				continue
			}
			text := fill(outer.quint, fill(inner.quint, "1"))
			want := fill(outer.json, fill(inner.json, "1"))
			module := "module main {\n  type T = Plain | Num(int) | Many(List[int]) | Both({ a: str, b: Size })\n  type Size = Small | Large\n  pure val cases = [" + text + "]\n}"
			want = `{"version":1,"cases":[` + want + `]}`
			d, err := makeText(t, module, false)
			if err != nil {
				t.Errorf("%s: %v", text, err)
				continue
			}
			if got := compact(t, d.JSON); got != compact(t, []byte(want)) {
				t.Errorf("%s: got %s, want %s", text, got, want)
			}
			n++
		}
	}
	t.Logf("%d values", n)
}

// same reports whether some JSON says what a value is. It is the reverse of writer.value, and only knows what manual/src/data-files.md says.
func same(v value.Value, j any) bool {
	list := func(vs []value.Value) bool {
		js, ok := j.([]any)
		if !ok || len(js) != len(vs) {
			return false
		}
		for i := range vs {
			if !same(vs[i], js[i]) {
				return false
			}
		}
		return true
	}
	switch v := v.(type) {
	case value.Bool:
		return j == bool(v)
	case value.Int, *value.BigInt:
		n, ok := j.(jsontext.Value)
		return ok && string(n) == v.String()
	case *value.Str:
		return j == v.Text()
	case *value.List:
		return list(v.Elems())
	case *value.Tuple:
		return list(v.Elems())
	case value.Set:
		elems := v.Finite().Elems()
		for i := range len(elems) - 1 {
			if value.Compare(elems[i], elems[i+1]) >= 0 {
				return false
			}
		}
		return list(elems)
	case *value.Record:
		o, ok := j.(map[string]any)
		if !ok || len(o) != len(v.Shape().Names()) {
			return false
		}
		for _, name := range v.Shape().Names() {
			if f, ok := o[name]; !ok || !same(v.Field(name), f) {
				return false
			}
		}
		return true
	case *value.Variant:
		if value.Equal(v.Value(), value.Unit) {
			return j == v.Tag()
		}
		o, ok := j.(map[string]any)
		return ok && len(o) == 1 && same(v.Value(), o[v.Tag()])
	case *value.Map:
		o, ok := j.(map[string]any)
		if !ok || len(o) != v.Len() {
			return false
		}
		for _, k := range v.Keys().Elems() {
			name := strings.Trim(k.String(), `"`)
			if f, ok := o[name]; !ok || !same(v.Get(k), f) {
				return false
			}
		}
		return true
	}
	panic(fmt.Sprintf("what is %T", v))
}

// TestRandomValues reads random values back.
func TestRandomValues(t *testing.T) {
	// Numbers stay texts, since float64 cannot hold each.
	numbers := json.WithUnmarshalers(json.UnmarshalFromFunc(func(d *jsontext.Decoder, to *any) error {
		if d.PeekKind() != '0' {
			return errors.ErrUnsupported
		}
		v, err := d.ReadValue()
		*to = v.Clone()
		return err
	}))
	ok, refused := 0, 0
	for seed := range uint64(150) {
		t.Run(strconv.Itoa(int(seed)), func(t *testing.T) {
			vs := specgen.NewValues(seed, 20, 3, false)
			p, main, err := specgen.Load(map[string]string{"main.qnt": vs.Text})
			if err != nil {
				t.Fatal(err)
			}
			for _, name := range vs.Names {
				program, err := compile.Value(p, main, name)
				if err != nil {
					t.Fatal(err)
				}
				v, err := check.Value(t.Context(), program)
				if err != nil {
					// Some read a variable.
					continue
				}
				write := func(how func(w *writer)) ([]byte, error) {
					w := &writer{stop: func() error { return nil }}
					return w.text(name, func() { how(w) })
				}
				b, err := write(func(w *writer) { w.value(v) })
				if err != nil {
					if !strings.Contains(err.Error(), "a map has the key") && !strings.Contains(err.Error(), "too large") {
						t.Errorf("%s: %v", name, err)
					}
					refused++
					continue
				}
				var j any
				if err := json.Unmarshal(b, &j, numbers); err != nil {
					t.Fatalf("%s: %v: %s", name, err, b)
				}
				if !same(v, j) {
					t.Errorf("%s: %v became %s", name, v, b)
				}
				ok++
				if lines, err := write(func(w *writer) { w.lines(v) }); err != nil || compact(t, lines) != compact(t, bytes.Clone(b)) {
					t.Errorf("%s: on several lines, it is %s", name, lines)
				}
			}
		})
	}
	t.Logf("%d values, and %d that the format refuses", ok, refused)
	if ok < 1000 || refused < 10 {
		t.Error("these are too few")
	}
}
