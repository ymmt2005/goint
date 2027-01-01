package codeflow

import (
	"context"
	"errors"
	"fmt"
	"io"
	"maps"
	"net/http"
	"net/http/cookiejar"
	"net/http/httptest"
	"net/url"
	"slices"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/examples/oauth/codeflow/model"
	"github.com/ymmt2005/goint/modeltest"
	"github.com/ymmt2005/goint/spec"
)

// modelServers has the servers by their names in the model.
var modelServers = map[model.Server]string{model.Honest: "https://honest.example", model.Evil: "https://evil.example"}

// modelWorld has the honest server and the client, which are the code under test, and all around them: the browsers and the server of the attacker.
type modelWorld struct {
	t         *testing.T
	browsers  map[model.Person]*http.Client
	transport http.RoundTripper

	flows    spec.Map[model.Verifier, model.Flow]
	requests map[model.Verifier]url.Values // what the client sent in each flow
	codes    spec.Map[model.Code, string]  // the real codes
	tokens   spec.Set[model.Token]
	// accounts are those that people should see in the client.
	accounts map[model.Person]string
	// received is what the evil server got.
	received []url.Values
}

func newModelWorld(t *testing.T) *modelWorld {
	w := &modelWorld{
		t: t, browsers: map[model.Person]*http.Client{}, requests: map[model.Verifier]url.Values{},
		accounts: map[model.Person]string{},
	}
	// The network is in memory, but HTTP, TLS and the names of the servers are as in a real one.
	mux := http.NewServeMux()
	w.transport = httptest.NewTestServer(t, mux).Client().Transport
	mux.Handle("app.example/", &Client{URL: app, ID: clientID, Servers: slices.Collect(maps.Values(modelServers)), Transport: w.transport})
	mux.Handle("honest.example/", &Server{
		Issuer: modelServers[model.Honest], Clients: map[string]string{clientID: app + "/callback"}, User: func(r *http.Request) string { return r.Header.Get(userHeader) },
	})
	mux.HandleFunc("evil.example/", func(rw http.ResponseWriter, r *http.Request) {
		r.ParseForm()
		w.received = append(w.received, r.Form)
		http.Error(rw, "thank you", http.StatusTeapot)
	})
	for _, person := range []model.Person{model.Victim, model.Attacker} {
		jar, err := cookiejar.New(nil)
		if err != nil {
			t.Fatal(err)
		}
		// The test looks at each redirect itself.
		w.browsers[person] = &http.Client{Transport: w.transport, Jar: jar, CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
	}
	return w
}

// open opens a URL in the browser of a person. It returns the page, and where the server sends the browser to: a URL with its parameters, or an empty string.
func (w *modelWorld) open(person model.Person, to string, q url.Values) (page, next string, params url.Values) {
	w.t.Helper()
	req, err := http.NewRequest("GET", to+"?"+q.Encode(), nil)
	w.must(err)
	req.Header.Set(userHeader, string(person))
	resp, err := w.browsers[person].Do(req)
	w.must(err)
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	w.must(err)
	if resp.StatusCode == http.StatusFound {
		next, query, _ := strings.Cut(resp.Header.Get("Location"), "?")
		params, err := url.ParseQuery(query)
		w.must(err)
		return string(b), next, params
	}
	return string(b), "", nil
}

// must stops the test if something broke. This is not a refusal.
func (w *modelWorld) must(err error) {
	w.t.Helper()
	if err != nil {
		w.t.Fatal(err)
	}
}

// Start, Authorize, Respond and Steal are the actions of the model. The error says that the client or the honest server refuses.

func (w *modelWorld) Start(flow model.Verifier, browser model.Person, server model.Server) error {
	_, next, request := w.open(browser, app+"/login", url.Values{"server": {modelServers[server]}})
	w.requests[flow] = request
	for name, url := range modelServers {
		if next == url+"/authorize" {
			w.flows.Set(flow, model.Flow{Browser: browser, Server: name})
		}
	}
	if server == model.Evil {
		w.open(browser, next, request)
	}
	return nil
}

// Authorize sends the request of a flow to the honest server. The attacker writes one if there is no such flow.
func (w *modelWorld) Authorize(user model.Person, flow model.Verifier) error {
	request := maps.Clone(w.requests[flow])
	if request == nil {
		request = url.Values{"response_type": {"code"}, "client_id": {clientID}, "redirect_uri": {app + "/callback"}, "code_challenge_method": {"S256"}}
	}
	if flow == model.MadeUp {
		request.Set("code_challenge", challenge(evilVerifier))
	}
	_, next, response := w.open(user, modelServers[model.Honest]+"/authorize", request)
	if iss := response.Get("iss"); next != app+"/callback" || iss != modelServers[model.Honest] {
		w.t.Fatalf("the honest server sends the browser to %q, and says that it is %q", next, iss)
	}
	if !response.Has("code") {
		return errors.New(response.Get("error"))
	}
	w.codes.Set(model.Code{User: user, Challenge: flow}, response.Get("code"))
	return nil
}

func (w *modelWorld) Respond(flow model.Verifier, code model.Code, issuer model.Server) error {
	browser, received := w.flows.At(flow).Browser, len(w.received)
	page, next, _ := w.open(browser, app+"/callback", url.Values{"code": {w.codes.At(code)}, "iss": {modelServers[issuer]}, "state": w.requests[flow]["state"]})
	if next == "" {
		if len(w.received) > received {
			return nil // The client has sent the code to the evil server, so it has not refused the response.
		}
		return errors.New(page)
	}
	if next != "/" {
		w.t.Fatalf("the client sends the browser to %q after signing in", next)
	}
	account, _, _ := w.open(browser, app+"/", nil)
	user, ok := strings.CutSuffix(account, " at "+modelServers[model.Honest])
	if !ok {
		w.t.Fatalf("the client has signed in %q", account)
	}
	w.accounts[browser] = account
	w.tokens.Add(model.Token{Holder: browser, Code: model.Code{User: model.Person(user), Challenge: code.Challenge}})
	return nil
}

// Steal is the attacker, who uses the same code as the client.
func (w *modelWorld) Steal(code model.Code, verifier model.Verifier) error {
	user, err := (&Client{Transport: w.transport}).redeem(context.Background(), modelServers[model.Honest], url.Values{
		"grant_type": {"authorization_code"}, "client_id": {clientID}, "code": {w.codes.At(code)}, "code_verifier": {w.knownVerifiers().At(verifier)},
	})
	if errors.Is(err, errRefused) {
		return err
	}
	w.must(err)
	w.tokens.Add(model.Token{Holder: model.Attacker, Code: model.Code{User: model.Person(user), Challenge: code.Challenge}})
	return nil
}

// knownVerifiers returns the verifiers that the attacker has. It tries everything that its server got.
func (w *modelWorld) knownVerifiers() (known spec.Map[model.Verifier, string]) {
	known.Set(model.MadeUp, evilVerifier)
	for _, form := range w.received {
		for _, values := range form {
			for flow, request := range w.requests {
				if request.Get("code_challenge") == challenge(values[0]) {
					known.Set(flow, values[0])
				}
			}
		}
	}
	return known
}

// knownCodes returns the codes that the attacker has: those that came to its own browser, and those that its server got.
func (w *modelWorld) knownCodes() spec.Set[model.Code] {
	return spec.Filter(w.codes.Keys(), func(code model.Code) bool {
		return code.User == model.Attacker || slices.ContainsFunc(w.received, func(form url.Values) bool { return form.Get("code") == w.codes.At(code) })
	})
}

// Same compares what happened with the model.
func (w *modelWorld) Same(want *model.CodeFlow) error {
	for person := range w.browsers {
		if account, _, _ := w.open(person, app+"/", nil); account != w.accounts[person] {
			return fmt.Errorf("the client shows the %s the account %q, want %q", person, account, w.accounts[person])
		}
	}
	return errors.Join(
		sameValue("flows", w.flows, want.Flows),
		sameValue("issued codes", w.codes.Keys(), want.Issued),
		sameValue("tokens", w.tokens, want.Tokens),
		sameValue("codes that the attacker knows", w.knownCodes(), want.KnownCodes),
		sameValue("verifiers that the attacker knows", w.knownVerifiers().Keys(), want.KnownVerifiers),
	)
}

func sameValue[T comparable](what string, got, want T) error {
	if got != want {
		return fmt.Errorf("%s: got %v, want %v", what, got, want)
	}
	return nil
}

func TestModelAlone(t *testing.T) { modeltest.Check[model.Setting, *model.CodeFlow](t, "model") }

// TestModel makes the runs of the model happen with real requests, and compares the server and the client with the model after each call.
func TestModel(t *testing.T) { modeltest.Run(t, "model", "private", newModelWorld) }
