package main

import (
	"errors"
	"testing"
)

// TestAnswerOf uses texts that Quint 0.35.1 prints.
func TestAnswerOf(t *testing.T) {
	for text, want := range map[string]answer{
		"Error: Invariant q_inv is violated by the initial state:":                                              violated,
		"Error: The invariant of q_inv is equal to FALSE":                                                       violated,
		"TLC can't handle a number this big.\nerror: TLC encountered an error":                                  mistake,
		"error: internal error: while parsing in Apalache:\n'requirement failed: Expected F to be a binary op'": mistake,
		"error: Failed to bind to address localhost/127.0.0.1:8822":                                             "",
		"error: parsing failed":      "",
		"error: typechecking failed": "",
		"signal: killed":             "",
	} {
		switch got, err := answerOf(errors.New(text)); {
		case got != want:
			t.Errorf("%q: got %q, want %q", text, got, want)
		case (err != nil) != (want == ""):
			t.Errorf("%q: got the error %v", text, err)
		}
	}
	if got, err := answerOf(nil); got != holds || err != nil {
		t.Errorf("without an error: got %q and %v", got, err)
	}
}
