package login

import (
	"errors"
	"fmt"
	"testing"
	"time"

	"github.com/ymmt2005/goint/examples/login/model"
	"github.com/ymmt2005/goint/modeltest"
)

// modelView returns a code as the model sees it.
func modelView(c code, now time.Time) model.Code {
	switch {
	case c.used:
		return model.Code{State: model.Used, Wrong: c.wrong}
	case !now.Before(c.expires):
		return model.Code{State: model.Expired, Wrong: c.wrong}
	}
	return model.Code{State: model.Open, Wrong: c.wrong}
}

// modelAnswer returns what the server says as the model has it. An error that the model does not know is a mistake.
func modelAnswer(err error) (model.Answer, error) {
	for _, e := range []error{ErrUsed, ErrExpired, ErrLocked, ErrWrong} {
		if errors.Is(err, e) {
			return model.Answer(err.Error()), nil
		}
	}
	return model.SignedIn, err
}

// TestModelCases compares the decision with the model, for every entry in every state of a code.
func TestModelCases(t *testing.T) {
	for _, state := range []model.CodeState{model.Open, model.Used, model.Expired} {
		for wrong := range model.MaxWrong + 1 {
			for _, right := range []bool{false, true} {
				before := model.Code{State: state, Wrong: wrong}
				c := code{text: "right", expires: start.Add(validFor), used: state == model.Used, wrong: wrong}
				now, text := start, "guess"
				if state == model.Expired {
					now = c.expires
				}
				if right {
					text = c.text
				}
				after, err := c.enter(text, now)
				answer, err := modelAnswer(err)
				if err != nil {
					t.Error(err)
				}
				wantCode, wantAnswer := before.Enter(right)
				if got := modelView(after, now); got != wantCode || answer != wantAnswer {
					t.Errorf("%+v, right: %v: got %+v and %q, want %+v and %q", before, right, got, answer, wantCode, wantAnswer)
				}
			}
		}
	}
}

// modelServer is the real server with the method for each action of the model. The times and the mails are those of driver.
type modelServer struct{ *driver }

func (s modelServer) Send() error {
	s.server.Send(person)
	s.uses = 0
	return nil
}

func (s modelServer) Expire() error {
	s.now = s.now.Add(validFor)
	return nil
}

func (s modelServer) Enter(what model.Entry) (model.Answer, error) {
	var text string
	switch what {
	case model.Last:
		text = s.mailed[len(s.mailed)-1]
	case model.Old:
		text = s.mailed[len(s.mailed)-2]
	case model.Guess:
		text = "guess"
	default:
		return "", fmt.Errorf("there is no entry %q", what)
	}
	answer, err := modelAnswer(s.server.Enter(person, text))
	if answer == model.SignedIn {
		s.uses++
	}
	return answer, err
}

func (s modelServer) Same(want *model.Login) error {
	got := model.Login{Code: modelView(s.server.codes[person], s.now), Sent: len(s.mailed), Uses: s.uses}
	if got != *want {
		return fmt.Errorf("the server has %+v, want %+v", got, *want)
	}
	return nil
}

func TestModelAlone(t *testing.T) { modeltest.Check[*model.Login](t, "model") }

// TestModel makes the runs of the model happen in the server, and compares the server with the model after each call.
func TestModel(t *testing.T) {
	modeltest.Run(t, "model", "", func(*testing.T) modelServer { return modelServer{newDriver()} })
}
