// Package model is the authorization code flow of OAuth 2.1 with an attacker, as ../../code_flow.qnt. It is a port for an experiment with models in Go, see docs/gointml.md.
//
// A public client, such as a desktop app, works with two authorization servers. One is honest. The attacker runs the other one.
// Both the victim and the attacker have an account at the honest server, and both use the client, each in their own browser.
//
// The attacker can:
//   - send the victim's browser to the honest server with a request that it wrote
//   - send any browser back to the client with a response that it wrote
//   - redeem codes itself, because a public client has no secret
//   - read every response to a client, in a setting with Leak
//
// The model ASSUMES that the attacker cannot read the requests that a browser sends to the honest server. That is attacker A4 of RFC 9700.
// It would know the code challenge of the victim's flow, and PKCE would not stop it from signing the victim in to the attacker's account.
//
// If the server asks people, the model also ASSUMES something about the victim. See Setting.
//
// The model leaves out state, since PKCE also stops forged responses (RFC 9700, 4.7.1). It also leaves out scopes, refresh tokens, the checks
// of the redirect URI and the client ID, that a code expires, and that a second use of a code should revoke its tokens (RFC 6749, 4.1.2).
//
// RFC 7636 (PKCE), RFC 9207 (iss), RFC 9700 (best current practice): 2.1.1, 4.4, 4.5, 4.7, 4.8.
package model

import "github.com/ymmt2005/goint/spec"

const (
	// Without PKCE, a forged response signs the victim in to the account of the attacker. This is the request forgery of RFC 9700, 4.7.
	// If the responses can also be read, the code is enough to get in.
	//goint:mutant the server knows no PKCE
	//@breaks NoForeignAccount, VictimIsSafe
	//@- true
	//@+ false

	// PKCE: the server wants a code challenge, and compares it with the verifier.
	PKCE = true

	// If PKCE is optional, the attacker leaves the challenge out of its own request, and the code works with every verifier. So PKCE in the client is not enough.
	// This is the downgrade attack of RFC 9700, 4.8.
	//goint:mutant PKCE is optional
	//@breaks NoForeignAccount
	//@- false
	//@+ true

	// PKCEOptional: the server also takes requests without a code challenge, as from old clients. Then it has nothing to compare the verifier with, and ignores it.
	PKCEOptional = false
)

// Setting is what can be different where the design is in use. It must hold in each of the Settings.
type Setting struct {
	// Leak: others can read the responses to the client. Another app has the same URI scheme, or the URL ends up in a log.
	Leak bool
	// Consent: the server asks people before it issues a code. The victim does not agree if it is not signing in at this server.
	Consent bool
	// Attentive: the victim also never takes a request of the attacker for its own while it is signing in.
	// No page can ensure that, since both requests look the same (RFC 9700, 4.5.4).
	Attentive bool
}

var Settings = map[string]Setting{
	// Nobody else can read the responses. The server need not ask then.
	// OAuth 2.1, 7.3.1 still wants it to ask, unless it can be sure who the client is.
	"private": {},

	// Others can read the responses. Even with PKCE, this needs a victim who recognizes each request of the attacker.

	// The attacker sends the victim to the server with a challenge of its own, reads the code, and has the verifier.
	//goint:mutant the server does not ask
	//@breaks VictimIsSafe
	//@- Consent: true
	//@+ Consent: false

	// The victim is signing in, and agrees to the request of the attacker by mistake. This is the limitation of RFC 9700, 4.5.4.
	//goint:mutant the victim does not look closely
	//@breaks VictimIsSafe
	//@- Attentive: true
	//@+ Attentive: false
	"leak": {Leak: true, Consent: true, Attentive: true},
}

// Person is somebody with a browser and an account at the honest server.
type Person string

const (
	Victim   Person = "victim"
	Attacker Person = "attacker"
)

// Server is an authorization server.
type Server string

const (
	Honest Server = "honest"
	Evil   Server = "evil"
)

// Verifier is the name of a flow. It also stands for the code verifier of the flow, and for the challenge that belongs to it.
type Verifier string

const (
	Flow1 Verifier = "flow1"
	Flow2 Verifier = "flow2"
	// MadeUp is a verifier that the attacker made up.
	MadeUp Verifier = "made up"
	// NoChallenge is what a request without a code challenge has.
	NoChallenge Verifier = "none"
)

func people() spec.Set[Person]  { return spec.SetOf(Victim, Attacker) }
func servers() spec.Set[Server] { return spec.SetOf(Honest, Evil) }
func flows() spec.Set[Verifier] { return spec.SetOf(Flow1, Flow2) }

// Flow is a flow that the client started.
type Flow struct {
	Browser Person
	Server  Server
}

// Code is a code of the honest server. The model does not tell codes apart that the same person got for the same challenge.
type Code struct {
	User      Person
	Challenge Verifier
}

// Token says who holds an access token of the honest server, and the code that it came from.
type Token struct {
	Holder Person
	Code   Code
}

// CodeFlow is the state.
type CodeFlow struct {
	Setting Setting

	Flows spec.Map[Verifier, Flow]
	// Issued has the codes that the honest server issued, and Redeemed those that it exchanged for a token.
	Issued, Redeemed spec.Set[Code]
	Tokens           spec.Set[Token]
	// KnownCodes and KnownVerifiers are what the attacker learned.
	KnownCodes     spec.Set[Code]
	KnownVerifiers spec.Set[Verifier]
	// Reused is a ghost: the codes that gave more than one token.
	Reused spec.Set[Code]
}

func (s *CodeFlow) Init(setting Setting) {
	s.Setting = setting
	s.KnownVerifiers = spec.SetOf(MadeUp)
}

// Step says what the client, the people and the attacker try. What they cannot do or know is here, and what the code must refuse is in the actions.
func (s *CodeFlow) Step() {
	spec.Any(
		func() {
			flow := spec.OneOf(flows())
			browser := spec.OneOf(people())
			server := spec.OneOf(servers())
			spec.Require(!s.started(flow))
			s.Start(flow, browser, server)
		},
		func() {
			user := spec.OneOf(people())
			challenge := spec.OneOf(flows().Union(spec.SetOf(MadeUp, NoChallenge)))
			spec.Require(s.isOwnRequest(user, challenge) || s.attackerCanAsk(challenge))

			//goint:mutant the victim agrees to a request that the client made for somebody else
			//@breaks VictimIsSafe
			//@- s.victimAgrees(challenge)
			//@+ s.started(challenge)
			spec.Require(!s.Setting.Consent || user != Victim || s.victimAgrees(challenge))
			spec.Require(!s.Issued.Has(Code{user, challenge}))
			s.Authorize(user, challenge)
		},
		func() {
			flow := spec.OneOf(flows())
			code := spec.OneOf(s.Issued)
			issuer := spec.OneOf(servers())
			spec.Require(s.started(flow))
			spec.Require(s.isGenuine(flow, code, issuer) || s.KnownCodes.Has(code))
			s.Respond(flow, code, issuer)
		},
		func() {
			code := spec.OneOf(s.KnownCodes)
			verifier := spec.OneOf(s.KnownVerifiers)
			s.Steal(code, verifier)
		},
	)
}

// Start is the client, which sends a browser to a server.
func (s *CodeFlow) Start(flow Verifier, browser Person, server Server) {
	s.Flows.Set(flow, Flow{browser, server})
}

// Authorize is the honest server, which gets a request from the browser of a user, and issues a code.
func (s *CodeFlow) Authorize(user Person, challenge Verifier) {
	spec.RefuseIf(PKCE && !PKCEOptional && challenge == NoChallenge)
	code := Code{user, challenge}
	s.Issued.Add(code)
	if s.Setting.Leak || user == Attacker {
		s.KnownCodes.Add(code)
	}
}

// Respond is the client, which gets a response in a flow, and sends the code to the server of the flow.
func (s *CodeFlow) Respond(flow Verifier, code Code, issuer Server) {
	f := s.Flows.At(flow)

	// The response names the server that sent it (RFC 9207). Without this check, the client takes the code of the honest server to the evil one.
	// This is the mix-up attack of RFC 9700, 4.4.

	//goint:mutant the client does not look at who sent the response
	//@breaks VictimIsSafe
	//@- spec.RefuseIf(issuer != f.Server)
	spec.RefuseIf(issuer != f.Server)
	if f.Server == Evil {
		s.KnownCodes.Add(code)
		s.KnownVerifiers.Add(flow)
		return
	}
	s.exchange(f.Browser, code, flow)
}

// Steal is the attacker, who sends a code to the honest server itself.
func (s *CodeFlow) Steal(code Code, verifier Verifier) {
	s.exchange(Attacker, code, verifier)
}

// exchange is the token endpoint of the honest server, which exchanges a code for a token.
func (s *CodeFlow) exchange(holder Person, code Code, verifier Verifier) {
	spec.RefuseIf(PKCE && code.Challenge != verifier && !(PKCEOptional && code.Challenge == NoChallenge))

	//goint:mutant a code works more than once
	//@breaks CodeWorksOnce
	//@- spec.RefuseIf(s.Redeemed.Has(code))
	spec.RefuseIf(s.Redeemed.Has(code))
	if s.Redeemed.Has(code) { // Only the mutant gets here.
		s.Reused.Add(code)
	}
	s.Redeemed.Add(code)
	s.Tokens.Add(Token{holder, code})
}

func (s *CodeFlow) started(flow Verifier) bool { return s.Flows.Has(flow) }

// attackerCanAsk says whether the attacker can write a request with this challenge: it made the challenge, or the client sent it to the
// attacker's server or to the attacker's browser.
func (s *CodeFlow) attackerCanAsk(challenge Verifier) bool {
	return challenge == MadeUp || challenge == NoChallenge || s.Flows.At(challenge).Server == Evil || s.Flows.At(challenge).Browser == Attacker
}

// isOwnRequest says whether the user started this flow at the honest server.
func (s *CodeFlow) isOwnRequest(user Person, challenge Verifier) bool {
	return s.Flows.At(challenge) == Flow{user, Honest}
}

// victimAgrees says whether the victim agrees on the page of the server.
func (s *CodeFlow) victimAgrees(challenge Verifier) bool {
	return s.isOwnRequest(Victim, challenge) ||
		!s.Setting.Attentive && spec.Exists(flows(), func(f Verifier) bool { return s.isOwnRequest(Victim, f) })
}

// isGenuine says whether the honest server sent this response itself. If the flow is at the evil server, that server chose the challenge, and sent
// the browser on to the honest one.
func (s *CodeFlow) isGenuine(flow Verifier, code Code, issuer Server) bool {
	return issuer == Honest && code.User == s.Flows.At(flow).Browser &&
		(code.Challenge == flow || s.Flows.At(flow).Server == Evil && s.attackerCanAsk(code.Challenge))
}

// VictimIsSafe: the attacker gets no access to the account of the victim.
func (s *CodeFlow) VictimIsSafe() bool {
	return spec.ForAll(s.Tokens, func(t Token) bool { return t.Holder != Attacker || t.Code.User != Victim })
}

// NoForeignAccount: the victim does not work in the account of the attacker without noticing.
func (s *CodeFlow) NoForeignAccount() bool {
	return spec.ForAll(s.Tokens, func(t Token) bool { return t.Holder != Victim || t.Code.User != Attacker })
}

// CodeWorksOnce is RFC 6749, 4.1.2.
func (s *CodeFlow) CodeWorksOnce() bool { return s.Reused.Len() == 0 }

// The checks above would also hold if nobody could sign in. So some state must reach each of these.

// VictimSignsIn is the ordinary case.
func (s *CodeFlow) VictimSignsIn() {
	spec.MustObserve(s.Tokens.Has(Token{Victim, Code{Victim, Flow1}}))
}

// BothSignIn has both signed in at the same time.
func (s *CodeFlow) BothSignIn() {
	spec.MustObserve(spec.ForAll(people(), func(p Person) bool {
		return spec.Exists(s.Tokens, func(t Token) bool { return t.Holder == p && t.Code.User == p })
	}))
}

// EvilServerGetsVerifier shows that the attacker does learn something.
func (s *CodeFlow) EvilServerGetsVerifier() {
	spec.MustObserve(spec.Exists(s.KnownVerifiers, func(v Verifier) bool { return v != MadeUp }))
}
