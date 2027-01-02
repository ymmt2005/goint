// Package model is signing in with a code that comes by mail, as ../login.qnt. It is a port for an experiment with models in Go, see docs/gointml.md.
//
// A person asks for a code, and enters it. A code works once and for a limited time. After some wrong entries, it does not work any more, so that nobody can try all codes. A new code replaces the old one.
package model

import "github.com/ymmt2005/goint/spec"

// MaxWrong wrong entries lock a code.
const MaxWrong = 3

// CodeState is the state of a code.
type CodeState string

const (
	Open    CodeState = "open"
	Used    CodeState = "used"
	Expired CodeState = "expired"
)

// Code is the last code that the server sent.
type Code struct {
	State CodeState
	Wrong int
}

// Answer is what the server says. The reasons to refuse an entry are those of the real server.
type Answer string

const (
	SignedIn  Answer = ""
	IsUsed    Answer = "used"
	IsExpired Answer = "expired"
	IsLocked  Answer = "locked"
	IsWrong   Answer = "wrong"
)

// Enter is what the server does with an entry. It returns the code after that. right says whether it is the code.
func (c Code) Enter(right bool) (Code, Answer) {
	//goint:mutant a code works again
	//@breaks CodeWorksOnce
	//@- c.State == Used
	//@+ false
	if c.State == Used {
		return c, IsUsed
	}
	if c.State == Expired {
		return c, IsExpired
	}

	//goint:mutant a code never locks
	//@breaks FewGuesses
	//@- c.Wrong >= MaxWrong
	//@+ c.Wrong > MaxWrong
	if c.Wrong >= MaxWrong {
		return c, IsLocked
	}
	if !right {
		c.Wrong++
		return c, IsWrong
	}
	c.State = Used
	return c, SignedIn
}

// Entry is what somebody enters.
type Entry string

const (
	Last Entry = "last"
	// Old is the code before the last one.
	Old   Entry = "old"
	Guess Entry = "guess"
)

// Login is the server, and how often a code has worked.
type Login struct {
	Code Code
	// Sent is how many codes the server has sent.
	Sent int
	// Uses is how often the last code has signed somebody in. No step looks at it.
	Uses int
}

func (l *Login) Init() { l.Code, l.Sent = Code{State: Open}, 1 }

// Step has every order of the steps, with up to two codes.
func (l *Login) Step() {
	spec.Any(
		func() { spec.Require(l.Sent < 2); l.Send() },
		func() { spec.Require(l.Code.State == Open); l.Expire() },
		func() {
			what := spec.OneOf(spec.SetOf(Last, Old, Guess))
			spec.Require(what != Old || l.Sent > 1)
			l.Enter(what)
		},
	)
}

// Send sends a new code.
func (l *Login) Send() {
	l.Code = Code{State: Open}
	l.Sent++
	l.Uses = 0
}

// Expire is when the time of the last code is over.
func (l *Login) Expire() { l.Code.State = Expired }

// Enter is an entry of somebody. Nothing here is a RefuseIf: a wrong entry counts, and the person wants to know the reason of every other no.
func (l *Login) Enter(what Entry) Answer {
	code, answer := l.Code.Enter(what == Last)
	l.Code = code
	if answer == SignedIn {
		l.Uses++
	}
	return answer
}

// CodeWorksOnce: nobody signs in with a code that somebody has used.
func (l *Login) CodeWorksOnce() bool { return l.Uses <= 1 }

// FewGuesses: nobody can try all codes.
func (l *Login) FewGuesses() bool { return l.Code.Wrong <= MaxWrong }

// SignsIn is the ordinary case.
func (l *Login) SignsIn() { spec.MustObserve(l.Uses == 1) }

// Locks: a code can have so many wrong entries.
func (l *Login) Locks() { spec.MustObserve(l.Code.Wrong == MaxWrong) }
