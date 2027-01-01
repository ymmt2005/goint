package codeflow

import (
	"context"
	"crypto/rand"
	"encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"slices"
	"strings"
	"sync"
	"time"
)

// Client is an app that people sign in to with their account at one of several servers. It is a public client, so it has no secret.
type Client struct {
	// URL is where the app is, and ID its name at the servers.
	URL, ID string
	// Servers are the issuers that people can choose from. Each is an https URL.
	Servers []string
	// Transport sends the requests to the servers, and checks their certificates. If it is nil, this is http.DefaultTransport.
	Transport http.RoundTripper

	mu       sync.Mutex
	sessions map[string]*session
}

// session is what the app knows about a browser.
type session struct {
	// account is who is signed in, with the server that says so, or an empty string.
	account string
	// flows are those that have not ended yet. The key is the state in the request.
	flows map[string]flow
}

type flow struct{ server, verifier string }

func (c *Client) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	s := c.session(w, r)
	switch r.URL.Path {
	case "/":
		c.mu.Lock()
		defer c.mu.Unlock()
		// A server chooses the text, so the browser must not take it for HTML.
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		w.Header().Set("X-Content-Type-Options", "nosniff")
		fmt.Fprint(w, s.account)
	case "/login":
		c.login(w, r, s)
	case "/callback":
		if err := c.callback(r, s); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		http.Redirect(w, r, "/", http.StatusFound)
	default:
		http.NotFound(w, r)
	}
}

// session returns the session of the browser, and starts one if there is none.
func (c *Client) session(w http.ResponseWriter, r *http.Request) *session {
	const name = "session"
	c.mu.Lock()
	defer c.mu.Unlock()
	if cookie, err := r.Cookie(name); err == nil && c.sessions[cookie.Value] != nil {
		return c.sessions[cookie.Value]
	}
	if c.sessions == nil {
		c.sessions = map[string]*session{}
	}
	id, s := rand.Text(), &session{flows: map[string]flow{}}
	c.sessions[id] = s
	http.SetCookie(w, &http.Cookie{Name: name, Value: id, Path: "/", Secure: true, HttpOnly: true, SameSite: http.SameSiteLaxMode})
	return s
}

// login sends the browser to the server that the person has chosen.
func (c *Client) login(w http.ResponseWriter, r *http.Request, s *session) {
	server := r.URL.Query().Get("server")
	if !slices.Contains(c.Servers, server) {
		http.Error(w, "unknown server", http.StatusBadRequest)
		return
	}
	// A verifier must have 43 characters or more.
	state, f := rand.Text(), flow{server: server, verifier: rand.Text() + rand.Text()}
	c.mu.Lock()
	s.flows[state] = f
	c.mu.Unlock()
	http.Redirect(w, r, server+"/authorize?"+url.Values{
		"response_type":         {"code"},
		"client_id":             {c.ID},
		"redirect_uri":          {c.URL + "/callback"},
		"state":                 {state},
		"code_challenge":        {challenge(f.verifier)},
		"code_challenge_method": {"S256"},
	}.Encode(), http.StatusFound)
}

// callback takes the response of a server, and signs the person in.
func (c *Client) callback(r *http.Request, s *session) error {
	q := r.URL.Query()
	c.mu.Lock()
	f, ok := s.flows[q.Get("state")]
	c.mu.Unlock()
	if !ok {
		return errors.New("this browser has not started to sign in")
	}
	if q.Get("iss") != f.server {
		return errors.New("the response is from another server")
	}
	user, err := c.redeem(r.Context(), f.server, url.Values{
		"grant_type":    {"authorization_code"},
		"client_id":     {c.ID},
		"code":          {q.Get("code")},
		"code_verifier": {f.verifier},
	})
	if err != nil {
		return err
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if _, ok := s.flows[q.Get("state")]; !ok {
		return errors.New("another response has ended this flow in the meantime")
	}
	// Another server can have a user with the same name.
	s.account = user + " at " + f.server
	delete(s.flows, q.Get("state"))
	return nil
}

var errRefused = errors.New("the server refuses the request")

// redeem exchanges a code for an access token, and returns whose account it is for.
func (c *Client) redeem(ctx context.Context, server string, form url.Values) (user string, err error) {
	var token struct {
		AccessToken string `json:"access_token"`
		TokenType   string `json:"token_type"`
	}
	if err := c.call(ctx, "POST", server+"/token", "", form, &token); err != nil {
		return "", err
	}
	if token.AccessToken == "" || !strings.EqualFold(token.TokenType, "Bearer") {
		return "", errors.New("the server gives no access token that the app can use")
	}
	var info struct {
		Sub string `json:"sub"`
	}
	if err := c.call(ctx, "GET", server+"/userinfo", token.AccessToken, nil, &info); err != nil {
		return "", err
	}
	if info.Sub == "" {
		return "", errors.New("the server does not say whose account it is")
	}
	return info.Sub, nil
}

// call sends a request to a server, and reads the answer into to.
func (c *Client) call(ctx context.Context, method, endpoint, token string, form url.Values, to any) error {
	req, err := http.NewRequestWithContext(ctx, method, endpoint, strings.NewReader(form.Encode()))
	if err != nil {
		return err
	}
	if form != nil {
		req.Header.Set("Content-Type", "application/x-www-form-urlencoded")
	}
	if token != "" {
		req.Header.Set("Authorization", "Bearer "+token)
	}
	// The certificate says who the server is, but not that it is honest. So it must not keep the app waiting, send it somewhere else, or fill its memory.
	client := http.Client{
		Transport:     c.Transport,
		Timeout:       10 * time.Second,
		CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse },
	}
	resp, err := client.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return fmt.Errorf("%w: %s", errRefused, resp.Status)
	}
	return json.UnmarshalRead(io.LimitReader(resp.Body, 1<<20), to)
}
