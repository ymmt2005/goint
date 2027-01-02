package goint_test

import (
	"context"
	"fmt"
	"log"

	"github.com/ymmt2005/goint"
)

const light = `module light {
  var color: str
  action init = color' = "red"
  action go = all { color == "red", color' = "green" }
  action stop = color' = "red"
  action step = any { go, stop }
  invariant known = color.in(Set("red", "green"))
}`

func Example() {
	m, err := goint.Load(goint.Spec{
		File:       "light.qnt",
		Invariants: []string{"known"},
		// Without this, Load reads the file.
		ReadFile: func(string) ([]byte, error) { return []byte(light), nil },
	})
	if err != nil {
		log.Fatal(err)
	}
	ctx := context.Background()
	r, err := m.Check(ctx, goint.CheckOptions{})
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(r.States, "states, fully checked:", r.FullyChecked(), "violations:", len(r.Violations))

	// Which steps are possible from each initial state?
	for first, err := range m.Next(ctx, nil) {
		if err != nil {
			log.Fatal(err)
		}
		for way, err := range m.Next(ctx, first.To) {
			if err != nil {
				log.Fatal(err)
			}
			color, err := way.To.Value("color")
			if err != nil {
				log.Fatal(err)
			}
			fmt.Println(way.Action, string(color))
		}
	}
	// Output:
	// 2 states, fully checked: true violations: 0
	// go "green"
	// stop "red"
}
