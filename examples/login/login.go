// Package login signs people in with a code that comes by mail. It is an example for the package mbt: login.qnt has the design, and the tests compare this code with it.
package login

import (
	"errors"
	"sync"
	"time"
)

const (
	maxWrong = 3
	validFor = 10 * time.Minute
)

// The reasons to refuse a code.
var (
	ErrUsed    = errors.New("used")
	ErrExpired = errors.New("expired")
	ErrLocked  = errors.New("locked")
	ErrWrong   = errors.New("wrong")
)

// code is the last code that a person got.
type code struct {
	text    string
	expires time.Time
	used    bool
	wrong   int
}

// enter decides on an entry, and returns the code after it.
func (c code) enter(text string, now time.Time) (code, error) {
	switch {
	case c.used:
		return c, ErrUsed
	case !now.Before(c.expires):
		return c, ErrExpired
	case c.wrong >= maxWrong:
		return c, ErrLocked
	case text != c.text:
		c.wrong++
		return c, ErrWrong
	}
	c.used = true
	return c, nil
}

// Server has the code of each person.
type Server struct {
	// Now returns the time, and Mail sends a code to a person.
	Now  func() time.Time
	Mail func(person, code string)
	// NewCode returns a code that nobody can guess.
	NewCode func() string

	mu    sync.Mutex
	codes map[string]code
}

// Send sends a person a new code. The old one does not work any more.
func (s *Server) Send(person string) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.codes == nil {
		s.codes = map[string]code{}
	}
	c := code{text: s.NewCode(), expires: s.Now().Add(validFor)}
	s.codes[person] = c
	s.Mail(person, c.text)
}

// Enter signs a person in, or returns why not.
func (s *Server) Enter(person, text string) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	c, ok := s.codes[person]
	if !ok {
		return ErrWrong
	}
	c, err := c.enter(text, s.Now())
	s.codes[person] = c
	return err
}
