package login

import (
	"fmt"
	"strconv"
	"testing"
	"time"

	"github.com/ymmt2005/goint/mbt"
)

// specCode is a code as the spec has it.
type specCode struct {
	State mbt.Variant `json:"state"`
	Wrong int         `json:"wrong"`
}

var start = time.Date(2030, 1, 1, 0, 0, 0, 0, time.UTC)

// view returns a code as the spec sees it.
func view(c code, now time.Time) specCode {
	switch {
	case c.used:
		return specCode{"Used", c.wrong}
	case !now.Before(c.expires):
		return specCode{"Expired", c.wrong}
	}
	return specCode{"Open", c.wrong}
}

// TestCases compares the decision with the spec, for every entry in every state of a code.
func TestCases(t *testing.T) {
	type specCase struct {
		Code  specCode `json:"code"`
		Right bool     `json:"right"`
		Want  struct {
			Answer mbt.Variant `json:"answer"`
			Code   specCode    `json:"code"`
		} `json:"want"`
	}
	for _, c := range mbt.Cases[[]specCase](t, mbt.Spec{File: "login.qnt", Module: "login_cases"}) {
		before := code{text: "right", expires: start.Add(validFor), used: c.Code.State == "Used", wrong: c.Code.Wrong}
		now, text := start, "guess"
		if c.Code.State == "Expired" {
			now = before.expires
		}
		if c.Right {
			text = "right"
		}
		after, err := before.enter(text, now)
		want := "signed in"
		if c.Want.Answer != "SignedIn" {
			if err := c.Want.Answer.Decode(&want); err != nil {
				t.Fatal(err)
			}
		}
		if got := view(after, now); got != c.Want.Code || answer(err) != want {
			t.Errorf("%+v, right: %v: got %+v and %q, want %+v and %q", c.Code, c.Right, got, answer(err), c.Want.Code, want)
		}
	}
}

func answer(err error) string {
	if err != nil {
		return err.Error()
	}
	return "signed in"
}

// state has the variables of the spec.
type state struct {
	Code   specCode `json:"code"`
	Sent   int      `json:"sent"`
	Uses   int      `json:"uses"`
	Answer string   `json:"answer"`
}

// driver makes the steps of the spec happen in the server.
type driver struct {
	server *Server
	now    time.Time
	// mailed are the codes that arrived, and uses is how often the last one signed the person in.
	mailed []string
	uses   int
	answer string
}

const person = "ann"

func newDriver() *driver {
	d := &driver{now: start}
	d.server = &Server{
		Now:     func() time.Time { return d.now },
		Mail:    func(_, code string) { d.mailed = append(d.mailed, code) },
		NewCode: func() string { return fmt.Sprintf("code %d", len(d.mailed)) },
	}
	d.server.Send(person)
	return d
}

func (d *driver) step(s mbt.Step) error {
	d.answer = ""
	switch s.Action {
	case "send":
		d.server.Send(person)
		d.uses = 0
	case "expire":
		d.now = d.now.Add(validFor)
	case "enter":
		var in struct {
			What string `json:"what"`
		}
		if err := s.With(&in); err != nil {
			return err
		}
		return d.enter(in.What)
	default:
		return fmt.Errorf("there is no step %v", s)
	}
	// The others have no data.
	return s.With(&struct{}{})
}

func (d *driver) enter(what string) error {
	last := len(d.mailed) - 1
	text := what
	switch what {
	case "last":
		text = d.mailed[last]
	case "old":
		text = d.mailed[last-1]
	case "guess":
	default:
		return fmt.Errorf("there is no entry %q", what)
	}
	err := d.server.Enter(person, text)
	if err == nil {
		d.uses++
	}
	d.answer = answer(err)
	return nil
}

func (d *driver) compare(want state) error {
	got := state{Code: view(d.server.codes[person], d.now), Sent: len(d.mailed), Uses: d.uses, Answer: d.answer}
	if got != want {
		return fmt.Errorf("the server has %+v, want %+v", got, want)
	}
	return nil
}

// TestHistories makes the runs of the spec happen in the server, and compares the server with the spec after each step.
func TestHistories(t *testing.T) {
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "login_histories.qnt"}) {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			d := newDriver()
			h.Replay(t, func(n int) error { return d.step(h.Steps[n]) }, d.compare)
		})
	}
}
