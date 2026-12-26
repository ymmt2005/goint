package conformance

import (
	"encoding/json"
	"maps"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/resolve"
)

// samePrograms compares what goint makes of a source file with the output of quint compile.
func samePrograms(t *testing.T, p *resolve.Program, main, compiled string, properties []string) {
	t.Helper()
	want, err := ir.ReadFile(compiled)
	if err != nil {
		t.Fatal(err)
	}
	m, err := p.Main(main)
	if err != nil {
		t.Fatal(err)
	}
	got, names, err := p.Flatten(m, slices.Concat([]string{"init", "step"}, properties)...)
	if err != nil {
		t.Fatal(err)
	}
	var from [][2]string
	for _, d := range want.Defs {
		if i := slices.Index([]string{"q::init", "q::step"}, d.Name); i >= 0 {
			from = append(from, [2]string{names[i], d.Expr.Name})
		}
	}
	for i, p := range properties {
		full, err := want.Given(p)
		if err != nil {
			t.Fatal(err)
		}
		from = append(from, [2]string{names[i+2], full})
	}
	if err := SameProgram(got, want, from); err != nil {
		t.Error(err)
	}
	slices.Sort(got.Vars)
	slices.Sort(want.Vars)
	if !slices.Equal(got.Vars, want.Vars) {
		t.Errorf("got the variables %q, want %q", got.Vars, want.Vars)
	}
}

func load(t *testing.T, path string) *resolve.Program {
	t.Helper()
	p, err := resolve.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func TestPrograms(t *testing.T) {
	t.Run("operators", func(t *testing.T) {
		want, err := ir.ReadFile("testdata/operators.ir.json")
		if err != nil {
			t.Fatal(err)
		}
		p := load(t, "operators.qnt")
		m, err := p.Main("")
		if err != nil {
			t.Fatal(err)
		}
		got, _, err := p.Flatten(m)
		if err != nil {
			t.Fatal(err)
		}
		var from [][2]string
		for _, d := range want.Defs {
			// The recorder adds init and step.
			if !strings.HasPrefix(d.Name, "q::") && d.Name != "init" && d.Name != "step" {
				from = append(from, [2]string{d.Name, d.Name})
			}
		}
		if err := SameProgram(got, want, from); err != nil {
			t.Error(err)
		}
	})

	var models Models
	b, err := os.ReadFile("testdata/models.want.json")
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &models); err != nil {
		t.Fatal(err)
	}
	p := load(t, "models.qnt")
	for name, m := range models.Models {
		t.Run(name, func(t *testing.T) {
			samePrograms(t, p, name, "testdata/"+name+".ir.json", slices.Sorted(maps.Keys(m.Holds)))
		})
	}

	var examplesWant Examples
	b, err = os.ReadFile(examples + "/testdata/want.json")
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &examplesWant); err != nil {
		t.Fatal(err)
	}
	for _, c := range examplesWant.Checks {
		if strings.HasPrefix(c.Name, "mutant") {
			continue
		}
		t.Run(c.Name, func(t *testing.T) {
			main := strings.Fields(c.Name)[0]
			samePrograms(t, load(t, examples+"/"+c.Source), main, examples+"/testdata/"+c.IR, slices.Concat(c.Holds, c.Reached))
		})
	}
}
