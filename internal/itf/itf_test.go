package itf

import (
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/check"
	"github.com/ymmt2005/goint/internal/value"
)

// TestMarshal checks the form of each kind of value. The traces of Quint are compared in cmd/goint.
func TestMarshal(t *testing.T) {
	large := value.Interval(value.Int(1), value.Int(5000))
	for _, c := range []struct {
		v    value.Value
		want string
	}{
		{value.Bool(true), `true`},
		{value.Int(-7), `{"#bigint":"-7"}`},
		{value.Pow(value.Int(2), value.Int(70)), `{"#bigint":"1180591620717411303424"}`},
		{value.NewStr("<é\"\\\n>"), `"<é\"\\\n>"`},
		{value.Unit, `{"#tup":[]}`},
		{value.NewTuple(value.Int(1), value.Bool(false)), `{"#tup":[{"#bigint":"1"},false]}`},
		{value.NewList(), `[]`},
		{value.NewList(value.NewStr("b"), value.NewStr("a")), `["b","a"]`},
		{value.NewSet(), `{"#set":[]}`},
		{value.NewSet(value.Int(2), value.Int(1)), `{"#set":[{"#bigint":"1"},{"#bigint":"2"}]}`},
		{value.NewMap(nil, nil), `{"#map":[]}`},
		{value.NewMap([]value.Value{value.NewStr("b"), value.NewStr("a")}, []value.Value{value.Bool(true), value.Bool(false)}), `{"#map":[["a",false],["b",true]]}`},
		{value.NewRecord(value.ShapeOf("a", "b"), []value.Value{value.Bool(true), value.Bool(false)}), `{"a":true,"b":false}`},
		{value.NewVariant("A", value.Unit), `{"tag":"A","value":{"#tup":[]}}`},
		{value.NewVariant("B", value.NewStr("x")), `{"tag":"B","value":"x"}`},
		{value.Settle(large), `{"#unserializable":"` + large.String() + `"}`},
		{nil, `none`},
	} {
		b, err := Marshal("a.qnt", "ok", &check.Trace{Vars: []string{"v"}, States: [][]value.Value{{c.v}}})
		if err != nil {
			t.Fatal(err)
		}
		got := strings.NewReplacer("\n", "", " ", "").Replace(string(b))
		_, got, _ = strings.Cut(got, `"states":[{"#meta":{"index":0}`)
		got, _, _ = strings.Cut(got, `}],"vars":["v"]}`)
		switch c.want {
		case "none":
			if got != "" {
				t.Errorf("a variable without a value: %s", got)
			}
		default:
			if want := `,"v":` + strings.ReplaceAll(c.want, " ", ""); got != want {
				t.Errorf("got %s, want %s", got, want)
			}
		}
	}
	if _, err := Marshal("a.qnt", "ok", &check.Trace{Vars: []string{"v"}, States: [][]value.Value{{value.NewStr("\xff")}}}); err == nil {
		t.Error("a string that is no UTF-8 gives no error")
	}
}
