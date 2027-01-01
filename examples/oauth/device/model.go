// Package device is the device authorization grant with an attacker, as ../device.qnt. It is a port for an experiment with models in Go, see docs/gointml.md.
//
// A device without a browser, such as a TV or a command line, shows a user code. A person enters the code on a page of the server, and decides there.
// Meanwhile, the device asks the server for a token again and again.
//
// The attacker can:
//   - start a request on a device of its own, and send the victim a link with the user code in it
//   - guess the user code of the victim's device, and answer on the page for it
//
// The model ASSUMES that the victim refuses a device that it does not know, if a page asks. So it shows that no token comes without that decision,
// and not that people decide well. RFC 10027 says that such a page alone is not enough, and lists other measures.
//
// The model leaves out scopes, how often a device may ask, and refresh tokens.
//
// RFC 8628: 3.3, 3.3.1, 3.4, 3.5, 5.1, 5.4. RFC 10027: 6.2.1.
package device

import "github.com/ymmt2005/goint/spec"

type Person string

// Each person has one device, which makes one request. So a Person is also the name of a device.
const (
	Victim   Person = "victim"
	Attacker Person = "attacker"
)

type Client string

const (
	// TVApp asked for the device codes.
	TVApp Client = "tv-app"
	// OtherApp may have seen them.
	OtherApp Client = "other-app"
)

// Phase is the state of a device code. It is nil if the device has not asked for a code yet.
type Phase interface{ isPhase() }

type (
	Waiting struct{}
	// Approved and Redeemed know who approved the code.
	Approved struct{ User Person }
	Denied   struct{}
	Expired  struct{}
	Redeemed struct{ User Person }
)

func (Waiting) isPhase()  {}
func (Approved) isPhase() {}
func (Denied) isPhase()   {}
func (Expired) isPhase()  {}
func (Redeemed) isPhase() {}

// Page is the page that asks a person about a device.
type Page struct{ User, Device Person }

// Answer is what a person says on the page.
type Answer struct {
	User, Device Person
	Yes          bool
}

type Token struct {
	Device, User Person
	Client       Client
}

// Grant is the state.
type Grant struct {
	Phases spec.Map[Person, Phase]
	// Pages has the pages that somebody saw.
	Pages  spec.Set[Page]
	Tokens spec.List[Token]
	// Answers and Expired are only for the invariants: the answers that the server accepted, and the devices whose code expired.
	Answers spec.Set[Answer]
	Expired spec.Set[Person]
}

func (s *Grant) Init() {}

func (s *Grant) Step() {
	user := spec.OneOf(people())
	device := spec.OneOf(people())
	spec.Any(
		func() { s.Begin(device) },
		func() { s.Open(user, device) },
		func() {
			yes := spec.OneOf(spec.SetOf(true, false))
			// The assumption about the victim.
			spec.Require(user != Victim || !yes || device == Victim)
			s.Answer(user, device, yes)
		},
		func() {
			client := spec.OneOf(spec.SetOf(TVApp, OtherApp))
			s.Poll(device, client)
		},
		func() {
			spec.Require(s.canExpire(device))
			s.Expire(device)
		},
	)
}

// Begin is a device that asks for a device code and a user code.
func (s *Grant) Begin(device Person) {
	spec.RefuseIf(s.Phases.At(device) != nil)
	s.Phases.Set(device, Waiting{})
}

// Open is a person who opens the page with a user code, which they typed or got in a link.
func (s *Grant) Open(user, device Person) {
	spec.RefuseIf(s.Phases.At(device) != Waiting{})

	// 3.3.1 says that the server should show the code and ask, and 5.4 says why.
	//goint:mutant a link with the user code in it approves the device
	//@breaks PhishingFails, OnlyAnAnswerApproves
	//@- s.Pages.Add(Page{user, device})
	//@+ s.Phases.Set(device, Approved{user})
	s.Pages.Add(Page{user, device})
}

// Answer is a person who answers on the page.
func (s *Grant) Answer(user, device Person, yes bool) {
	//goint:mutant another site can send the answer for a person
	//@breaks OnlyAnAnswerApproves
	//@- !s.Pages.Has(Page{user, device})
	//@+ false
	spec.RefuseIf(!s.Pages.Has(Page{user, device}))

	//goint:mutant a later answer replaces the first one
	//@breaks AnswerIsFinal
	//@- s.Phases.At(device) != Waiting{}
	//@+ s.Phases.At(device) != Waiting{} && s.Phases.At(device) != Denied{}
	spec.RefuseIf(s.Phases.At(device) != Waiting{})

	if yes {
		s.Phases.Set(device, Approved{user})
	} else {
		s.Phases.Set(device, Denied{})
	}
	s.Answers.Add(Answer{user, device, yes})
}

// Poll is a device that asks for its token. While nobody has approved the code, the server refuses.
func (s *Grant) Poll(device Person, client Client) {
	//goint:mutant any client can redeem a device code
	//@breaks DeviceCodeIsBoundToClient
	//@- client != TVApp
	//@+ false
	spec.RefuseIf(client != TVApp)

	approved, ok := s.Phases.At(device).(Approved)
	spec.RefuseIf(!ok)

	//goint:mutant a device code gives a token each time
	//@breaks DeviceCodeWorksOnce
	//@- s.Phases.Set(device, Redeemed{approved.User})
	//@+ spec.RefuseIf(s.Tokens.Len() >= 3)
	s.Phases.Set(device, Redeemed{approved.User})
	s.Tokens.Append(Token{device, approved.User, client})
}

// Expire is the end of the lifetime of a device code.
func (s *Grant) Expire(device Person) {
	//goint:mutant an approved device code does not expire
	//@breaks ExpiredCodeIsUseless
	//@- s.Phases.Set(device, Expired{})
	//@+ if s.Phases.At(device) == (Waiting{}) { s.Phases.Set(device, Expired{}) }
	s.Phases.Set(device, Expired{})
	s.Expired.Add(device)
}

func people() spec.Set[Person] { return spec.SetOf(Victim, Attacker) }

// canExpire leaves out what changes nothing, such as the end of a code that was redeemed before.
func (s *Grant) canExpire(device Person) bool {
	switch s.Phases.At(device).(type) {
	case Waiting, Approved:
		return true
	default:
		return false
	}
}

// PhishingFails: the attacker's device does not get into the account of the victim (5.4).
func (s *Grant) PhishingFails() bool {
	for _, t := range s.Tokens.All() {
		if t.Device == Attacker && t.User == Victim {
			return false
		}
	}
	return true
}

// OnlyAnAnswerApproves: a token needs a person who saw the page and agreed there (3.3 and 3.5).
func (s *Grant) OnlyAnAnswerApproves() bool {
	for _, t := range s.Tokens.All() {
		if !s.Pages.Has(Page{t.User, t.Device}) || !s.Answers.Has(Answer{t.User, t.Device, true}) {
			return false
		}
	}
	return true
}

// AnswerIsFinal: the first answer counts. This is a choice of the model, and not a rule of RFC 8628.
func (s *Grant) AnswerIsFinal() bool {
	for a := range s.Answers.All() {
		for b := range s.Answers.All() {
			if a != b && a.Device == b.Device {
				return false
			}
		}
	}
	return true
}

// DeviceCodeWorksOnce is a choice of the model, too. Authorization codes have such a rule.
func (s *Grant) DeviceCodeWorksOnce() bool {
	for i, a := range s.Tokens.All() {
		for j, b := range s.Tokens.All() {
			if i != j && a.Device == b.Device {
				return false
			}
		}
	}
	return true
}

// DeviceCodeIsBoundToClient: only the client that asked for the device code can use it. 3.4 wants the client to name itself in each request,
// and the model concludes that the server compares that. It does not stop an app that uses the name of another one.
func (s *Grant) DeviceCodeIsBoundToClient() bool {
	for _, t := range s.Tokens.All() {
		if t.Client != TVApp {
			return false
		}
	}
	return true
}

// ExpiredCodeIsUseless: an expired code gives no token (3.5).
func (s *Grant) ExpiredCodeIsUseless() bool {
	for _, t := range s.Tokens.All() {
		if s.Expired.Has(t.Device) {
			return false
		}
	}
	return true
}

func (s *Grant) hasToken(device, user Person) bool {
	for _, t := range s.Tokens.All() {
		if t.Device == device && t.User == user {
			return true
		}
	}
	return false
}

func (s *Grant) VictimSignsIn() { spec.MustObserve(s.hasToken(Victim, Victim)) }

func (s *Grant) VictimRefuses() { spec.MustObserve(s.Answers.Has(Answer{Victim, Attacker, false})) }

// GuessedCodeSignsIn is what remains possible: an attacker who guesses the victim's user code can sign the victim's device in to its own account.
// 5.1 asks for codes that are hard to guess, and for a limit on the guesses.
func (s *Grant) GuessedCodeSignsIn() { spec.MustObserve(s.hasToken(Victim, Attacker)) }
