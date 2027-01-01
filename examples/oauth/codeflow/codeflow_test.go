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
	"strconv"
	"strings"
	"testing"

	"github.com/ymmt2005/goint/mbt"
)

// These types are those of the model.
type (
	modelFlow struct {
		Browser string `json:"browser"`
		Server  string `json:"server"`
	}
	modelCode struct {
		User      string `json:"user"`
		Challenge string `json:"challenge"`
	}
	modelToken struct {
		Holder string    `json:"holder"`
		Code   modelCode `json:"code"`
	}
	state struct {
		Flows          map[string]modelFlow `json:"flows"`
		Issued         []modelCode          `json:"issued"`
		Tokens         []modelToken         `json:"tokens"`
		KnownCodes     []modelCode          `json:"knownCodes"`
		KnownVerifiers []string             `json:"knownVerifiers"`
		notCompared
	}
	// notCompared has what follows from the tokens.
	notCompared struct {
		Redeemed []modelCode `json:"redeemed"`
		Reused   []modelCode `json:"reused"`
	}
)

const (
	app          = "https://app.example"
	clientID     = "app"
	victim       = "victim"
	attacker     = "attacker"
	madeUp       = "made up"
	userHeader   = "Test-User" // who is signed in to the honest server in this browser
	evilVerifier = "a-verifier-that-the-attacker-made-up-with-43-characters-or-more"
)

// servers has the servers by their names in the model.
var servers = map[string]string{"honest": "https://honest.example", "evil": "https://evil.example"}

// world has the honest server and the client, which are the code under test, and all around them: the browsers and the server of the attacker.
type world struct {
	browsers  map[string]*http.Client
	transport http.RoundTripper

	flows    map[string]modelFlow
	requests map[string]url.Values // what the client sent in each flow
	codes    map[modelCode]string  // the real codes
	tokens   map[modelToken]bool
	// accounts are those that people should see in the client.
	accounts map[string]string
	// received is what the evil server got.
	received []url.Values
	refused  bool
}

func newWorld(t *testing.T) *world {
	w := &world{
		browsers: map[string]*http.Client{}, flows: map[string]modelFlow{}, requests: map[string]url.Values{}, codes: map[modelCode]string{}, tokens: map[modelToken]bool{},
		accounts: map[string]string{},
	}
	// The network is in memory, but HTTP, TLS and the names of the servers are as in a real one.
	mux := http.NewServeMux()
	w.transport = httptest.NewTestServer(t, mux).Client().Transport
	mux.Handle("app.example/", &Client{URL: app, ID: clientID, Servers: slices.Collect(maps.Values(servers)), Transport: w.transport})
	mux.Handle("honest.example/", &Server{
		Issuer: servers["honest"], Clients: map[string]string{clientID: app + "/callback"}, User: func(r *http.Request) string { return r.Header.Get(userHeader) },
	})
	mux.HandleFunc("evil.example/", func(rw http.ResponseWriter, r *http.Request) {
		r.ParseForm()
		w.received = append(w.received, r.Form)
		http.Error(rw, "thank you", http.StatusTeapot)
	})
	for _, person := range []string{victim, attacker} {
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
func (w *world) open(person, to string, q url.Values) (page, next string, params url.Values, err error) {
	req, err := http.NewRequest("GET", to+"?"+q.Encode(), nil)
	if err != nil {
		return "", "", nil, err
	}
	req.Header.Set(userHeader, person)
	resp, err := w.browsers[person].Do(req)
	if err != nil {
		return "", "", nil, err
	}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	if err != nil {
		return "", "", nil, err
	}
	if resp.StatusCode == http.StatusFound {
		next, query, _ := strings.Cut(resp.Header.Get("Location"), "?")
		params, err := url.ParseQuery(query)
		return string(b), next, params, err
	}
	return string(b), "", nil, nil
}

// The steps have the data of the actions in code_flow.qnt.

type start struct {
	Flow    string `json:"flow"`
	Browser string `json:"browser"`
	Server  string `json:"server"`
}

func (w *world) start(s start) error {
	_, next, request, err := w.open(s.Browser, app+"/login", url.Values{"server": {servers[s.Server]}})
	if err != nil {
		return err
	}
	w.requests[s.Flow] = request
	for name, server := range servers {
		if next == server+"/authorize" {
			w.flows[s.Flow] = modelFlow{s.Browser, name}
		}
	}
	if s.Server == "evil" {
		_, _, _, err = w.open(s.Browser, next, request)
	}
	return err
}

// authorize sends the request of a flow to the honest server. The attacker writes one if there is no such flow.
func (w *world) authorize(code modelCode) error {
	request := maps.Clone(w.requests[code.Challenge])
	if request == nil {
		request = url.Values{"response_type": {"code"}, "client_id": {clientID}, "redirect_uri": {app + "/callback"}, "code_challenge_method": {"S256"}}
	}
	if code.Challenge == madeUp {
		request.Set("code_challenge", challenge(evilVerifier))
	}
	_, next, response, err := w.open(code.User, servers["honest"]+"/authorize", request)
	if err != nil {
		return err
	}
	if iss := response.Get("iss"); next != app+"/callback" || iss != servers["honest"] {
		return fmt.Errorf("the honest server sends the browser to %q, and says that it is %q", next, iss)
	}
	if w.refused = !response.Has("code"); !w.refused {
		w.codes[code] = response.Get("code")
	}
	return nil
}

type respond struct {
	Flow string    `json:"flow"`
	Code modelCode `json:"code"`
	Iss  string    `json:"iss"`
}

func (w *world) respond(s respond) error {
	browser, received := w.flows[s.Flow].Browser, len(w.received)
	_, next, _, err := w.open(browser, app+"/callback", url.Values{"code": {w.codes[s.Code]}, "iss": {servers[s.Iss]}, "state": w.requests[s.Flow]["state"]})
	if err != nil {
		return err
	}
	if next == "" {
		// If the client has sent the code to the evil server, it has not refused the response.
		w.refused = len(w.received) == received
		return nil
	}
	if next != "/" {
		return fmt.Errorf("the client sends the browser to %q after signing in", next)
	}
	account, _, _, err := w.open(browser, app+"/", nil)
	if err != nil {
		return err
	}
	user, ok := strings.CutSuffix(account, " at "+servers["honest"])
	if !ok {
		return fmt.Errorf("the client has signed in %q", account)
	}
	w.accounts[browser] = account
	w.tokens[modelToken{browser, modelCode{user, s.Code.Challenge}}] = true
	return nil
}

type steal struct {
	Code     modelCode `json:"code"`
	Verifier string    `json:"verifier"`
}

func (w *world) steal(s steal) error {
	// The attacker uses the same code as the client.
	user, err := (&Client{Transport: w.transport}).redeem(context.Background(), servers["honest"], url.Values{
		"grant_type": {"authorization_code"}, "client_id": {clientID}, "code": {w.codes[s.Code]}, "code_verifier": {w.knownVerifiers()[s.Verifier]},
	})
	if w.refused = errors.Is(err, errRefused); w.refused {
		return nil
	}
	w.tokens[modelToken{attacker, modelCode{user, s.Code.Challenge}}] = true
	return err
}

// knownVerifiers returns the verifiers that the attacker has. It tries everything that its server got.
func (w *world) knownVerifiers() map[string]string {
	known := map[string]string{madeUp: evilVerifier}
	for _, form := range w.received {
		for _, values := range form {
			for flow, request := range w.requests {
				if request.Get("code_challenge") == challenge(values[0]) {
					known[flow] = values[0]
				}
			}
		}
	}
	return known
}

// knownCodes returns the codes that the attacker has: those that came to its own browser, and those that its server got.
func (w *world) knownCodes() map[modelCode]bool {
	known := map[modelCode]bool{}
	for code, text := range w.codes {
		if code.User == attacker || slices.ContainsFunc(w.received, func(form url.Values) bool { return form.Get("code") == text }) {
			known[code] = true
		}
	}
	return known
}

// take makes a step of the model happen.
func (w *world) take(step mbt.Step) error {
	w.refused = false
	if err := w.do(step); err != nil {
		return err
	}
	if w.refused != (len(step.Refused) > 0) {
		return fmt.Errorf("refused: %v, and the reasons for it are %q", w.refused, step.Refused)
	}
	return nil
}

func (w *world) do(step mbt.Step) error {
	switch step.Action {
	case "start":
		return decoded(step, w.start)
	case "authorize":
		return decoded(step, w.authorize)
	case "respond":
		return decoded(step, w.respond)
	case "steal":
		return decoded(step, w.steal)
	}
	return fmt.Errorf("there is no step %v", step)
}

func decoded[S any](step mbt.Step, do func(S) error) error {
	var s S
	if err := step.With(&s); err != nil {
		return err
	}
	return do(s)
}

// compare compares what happened with the model.
func (w *world) compare(want state) error {
	for person := range w.browsers {
		if account, _, _, err := w.open(person, app+"/", nil); err != nil || account != w.accounts[person] {
			return fmt.Errorf("the client shows the %s the account %q, want %q (%v)", person, account, w.accounts[person], err)
		}
	}
	return errors.Join(
		same("flows", w.flows, want.Flows),
		same("issued codes", keys(w.codes), set(want.Issued)),
		same("tokens", w.tokens, set(want.Tokens)),
		same("codes that the attacker knows", w.knownCodes(), set(want.KnownCodes)),
		same("verifiers that the attacker knows", keys(w.knownVerifiers()), set(want.KnownVerifiers)),
	)
}

func set[T comparable](list []T) map[T]bool {
	s := map[T]bool{}
	for _, v := range list {
		s[v] = true
	}
	return s
}

func keys[K comparable, V any](m map[K]V) map[K]bool { return set(slices.Collect(maps.Keys(m))) }

func same[K, V comparable](what string, got, want map[K]V) error {
	if !maps.Equal(got, want) {
		return fmt.Errorf("%s: got %v, want %v", what, got, want)
	}
	return nil
}

// TestHistories makes the runs of the model happen with real requests, and compares the server and the client with the model after each step.
func TestHistories(t *testing.T) {
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "../code_flow.qnt", Module: "code_flow_design"}) {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			w := newWorld(t)
			h.Replay(t, func(n int) error { return w.take(h.Steps[n]) }, w.compare)
		})
	}
}

// TestServerAlone has checks of the server that the model leaves out. The histories do not look for mistakes in them.
func TestServerAlone(t *testing.T) {
	const redirectURI = app + "/callback"
	s := &Server{Clients: map[string]string{clientID: redirectURI, "other": redirectURI}, User: func(r *http.Request) string { return r.Header.Get(userHeader) }}
	// send returns the answer to a good request with one change.
	send := func(method, path string, q url.Values, key, value string) *httptest.ResponseRecorder {
		q.Set(key, value)
		r := httptest.NewRequest(method, path+"?"+q.Encode(), nil)
		if method == "POST" {
			r = httptest.NewRequest(method, path, strings.NewReader(q.Encode()))
			r.Header.Set("Content-Type", "application/x-www-form-urlencoded")
		}
		r.Header.Set(userHeader, q.Get("user"))
		r.Header.Set("Authorization", q.Get("authorization"))
		w := httptest.NewRecorder()
		s.ServeHTTP(w, r)
		return w
	}
	authorize := func(key, value string) (status int, response url.Values) {
		w := send("GET", "/authorize", url.Values{
			"user": {"ann"}, "response_type": {"code"}, "client_id": {clientID}, "redirect_uri": {redirectURI}, "code_challenge": {challenge(evilVerifier)}, "code_challenge_method": {"S256"},
		}, key, value)
		to, err := url.Parse(w.Header().Get("Location"))
		if err != nil {
			t.Fatal(err)
		}
		return w.Code, to.Query()
	}
	for _, c := range []struct {
		key, value string
		status     int
		problem    string
	}{
		{"user", "", http.StatusUnauthorized, ""},
		{"client_id", "unknown", http.StatusBadRequest, ""},
		{"redirect_uri", "https://evil.example/", http.StatusBadRequest, ""},
		{"response_type", "token", http.StatusFound, "unsupported_response_type"},
		{"code_challenge_method", "plain", http.StatusFound, "invalid_request"},
	} {
		if status, response := authorize(c.key, c.value); status != c.status || response.Get("error") != c.problem || response.Has("code") {
			t.Errorf("%s=%s: got %d and %v", c.key, c.value, status, response)
		}
	}

	_, response := authorize("state", "a state")
	if response.Get("state") != "a state" {
		t.Errorf("the state is %q", response.Get("state"))
	}
	for _, c := range []struct {
		key, value string
		status     int
	}{
		{"client_id", "other", http.StatusBadRequest},
		{"grant_type", "password", http.StatusBadRequest},
		{"client_id", clientID, http.StatusOK},
	} {
		w := send("POST", "/token", url.Values{"grant_type": {"authorization_code"}, "client_id": {clientID}, "code": response["code"], "code_verifier": {evilVerifier}}, c.key, c.value)
		if w.Code != c.status {
			t.Errorf("%s=%s: got %d, want %d", c.key, c.value, w.Code, c.status)
		}
	}
	_, response = authorize("code_challenge", challenge(""))
	w := send("POST", "/token", url.Values{"grant_type": {"authorization_code"}, "client_id": {clientID}, "code": response["code"]}, "code_verifier", "")
	if w.Code != http.StatusBadRequest {
		t.Errorf("an empty verifier gives %d", w.Code)
	}

	s.tokens["a-token"] = "ann"
	for authorization, status := range map[string]int{
		"Bearer a-token": http.StatusOK, "bearer a-token": http.StatusOK, "Bearer  a-token": http.StatusOK, "Bearer unknown": http.StatusUnauthorized, "Basic a-token": http.StatusUnauthorized, "a-token": http.StatusUnauthorized,
	} {
		if w := send("GET", "/userinfo", url.Values{}, "authorization", authorization); w.Code != status {
			t.Errorf("Authorization: %s gives %d, want %d", authorization, w.Code, status)
		}
	}
}

// TestClientAlone does the same for the client.
func TestClientAlone(t *testing.T) {
	w := newWorld(t)
	if _, next, _, err := w.open(victim, app+"/login", url.Values{"server": {"https://unknown.example"}}); err != nil || next != "" {
		t.Errorf("the client sends the browser to %q (%v)", next, err)
	}
	if err := errors.Join(w.start(start{"flow1", victim, "honest"}), w.authorize(modelCode{victim, "flow1"})); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		what, browser string
		iss           []string
		accepted      bool
	}{
		{"in another browser", attacker, []string{servers["honest"]}, false},
		{"without the name of the server", victim, nil, false},
		{"as it must be", victim, []string{servers["honest"]}, true},
	} {
		_, next, _, err := w.open(c.browser, app+"/callback", url.Values{"code": {w.codes[modelCode{victim, "flow1"}]}, "iss": c.iss, "state": w.requests["flow1"]["state"]})
		if err != nil {
			t.Fatal(err)
		}
		if (next != "") != c.accepted {
			t.Errorf("a response %s is accepted: %v", c.what, next != "")
		}
	}
}

// TestBadAnswers has servers whose answers lack what the client needs, or are too long.
func TestBadAnswers(t *testing.T) {
	const good = `{"access_token": "a", "token_type": "Bearer"}`
	for _, c := range []struct{ token, userinfo, user string }{
		{good, `{"sub": "ann"}`, "ann"},
		{`{"token_type": "Bearer"}`, `{"sub": "ann"}`, ""},
		{`{"access_token": "a", "token_type": "DPoP"}`, `{"sub": "ann"}`, ""},
		{good, `{}`, ""},
		{good, strings.Repeat(" ", 1<<20) + `{"sub": "ann"}`, ""},
	} {
		mux := http.NewServeMux()
		mux.HandleFunc("/token", func(w http.ResponseWriter, _ *http.Request) { io.WriteString(w, c.token) })
		mux.HandleFunc("/userinfo", func(w http.ResponseWriter, _ *http.Request) { io.WriteString(w, c.userinfo) })
		client := &Client{Transport: httptest.NewTestServer(t, mux).Client().Transport}
		if user, err := client.redeem(t.Context(), servers["honest"], url.Values{}); user != c.user || (err == nil) != (c.user != "") {
			t.Errorf("%s and %.20s: got %q, %v", c.token, c.userinfo, user, err)
		}
	}
}

// TestTwoResponses has two responses for a flow at the same time. Only one of them can sign somebody in.
func TestTwoResponses(t *testing.T) {
	client := &Client{Servers: []string{servers["honest"]}}
	s := &session{flows: map[string]flow{"a state": {server: servers["honest"]}}}
	callback := func() error {
		return client.callback(httptest.NewRequest("GET", "/callback?"+url.Values{"state": {"a state"}, "iss": {servers["honest"]}}.Encode(), nil), s)
	}
	mux := http.NewServeMux()
	mux.HandleFunc("/token", func(w http.ResponseWriter, _ *http.Request) {
		io.WriteString(w, `{"access_token": "a", "token_type": "Bearer"}`)
	})
	var second error
	calls := 0
	mux.HandleFunc("/userinfo", func(w http.ResponseWriter, _ *http.Request) {
		if calls++; calls == 1 {
			second = callback() // while the first one still waits
		}
		io.WriteString(w, `{"sub": "ann"}`)
	})
	client.Transport = httptest.NewTestServer(t, mux).Client().Transport
	if first := callback(); first == nil || second != nil {
		t.Errorf("the first response gives %v, and the second one, which was faster, %v", first, second)
	}
}
