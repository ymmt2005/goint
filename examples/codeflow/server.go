// Package codeflow has a server and a client for the authorization code flow of OAuth 2.1. It is an example for the package mbt: the tests send real requests, including those of an attacker,
// and compare what happens with the model in ../oauth/code_flow.qnt.
//
// Do not use it for more than that. For instance, a code does not expire.
package codeflow

import (
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/json/v2"
	"net/http"
	"net/url"
	"regexp"
	"strings"
	"sync"
)

// Server is an authorization server.
type Server struct {
	// Issuer is the https URL of the server.
	Issuer string
	// Clients has the redirect URI of each client. It must have no query.
	Clients map[string]string
	// User returns who is signed in to this server in the browser that sent the request, or an empty string.
	User func(*http.Request) string

	mu     sync.Mutex
	codes  map[string]*grant
	tokens map[string]string // the user of each access token
}

// grant is what a code stands for.
type grant struct {
	user, client, challenge string
	used                    bool
}

func (s *Server) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	switch r.Method + " " + r.URL.Path {
	case "GET /authorize":
		s.authorize(w, r)
	case "POST /token":
		s.token(w, r)
	case "GET /userinfo":
		s.userinfo(w, r)
	default:
		http.NotFound(w, r)
	}
}

// authorize sends the browser back to the client with a code.
func (s *Server) authorize(w http.ResponseWriter, r *http.Request) {
	q := r.URL.Query()
	client := q.Get("client_id")
	redirectURI, ok := s.Clients[client]
	if !ok || q.Get("redirect_uri") != redirectURI {
		// The browser must not go to a URL that no client has registered.
		http.Error(w, "unknown client or redirect URI", http.StatusBadRequest)
		return
	}
	user := s.User(r)
	if user == "" {
		http.Error(w, "please sign in first", http.StatusUnauthorized)
		return
	}
	// iss tells the client which server has sent the response (RFC 9207).
	response := url.Values{"iss": {s.Issuer}, "state": {q.Get("state")}}
	switch {
	case q.Get("response_type") != "code":
		response.Set("error", "unsupported_response_type")
	case q.Get("code_challenge") == "" || q.Get("code_challenge_method") != "S256":
		response.Set("error", "invalid_request")
	default:
		code := rand.Text()
		s.mu.Lock()
		if s.codes == nil {
			s.codes = map[string]*grant{}
		}
		s.codes[code] = &grant{user: user, client: client, challenge: q.Get("code_challenge")}
		s.mu.Unlock()
		response.Set("code", code)
	}
	http.Redirect(w, r, redirectURI+"?"+response.Encode(), http.StatusFound)
}

// token exchanges a code for an access token.
func (s *Server) token(w http.ResponseWriter, r *http.Request) {
	if r.PostFormValue("grant_type") != "authorization_code" {
		reply(w, http.StatusBadRequest, map[string]string{"error": "unsupported_grant_type"})
		return
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	g, ok := s.codes[r.PostFormValue("code")]
	verifier := r.PostFormValue("code_verifier")
	if !ok || g.used || g.client != r.PostFormValue("client_id") || !verifiers.MatchString(verifier) || g.challenge != challenge(verifier) {
		reply(w, http.StatusBadRequest, map[string]string{"error": "invalid_grant"})
		return
	}
	g.used = true
	token := rand.Text()
	if s.tokens == nil {
		s.tokens = map[string]string{}
	}
	s.tokens[token] = g.user
	reply(w, http.StatusOK, map[string]string{"access_token": token, "token_type": "Bearer"})
}

// userinfo says to whom an access token belongs.
func (s *Server) userinfo(w http.ResponseWriter, r *http.Request) {
	scheme, token, _ := strings.Cut(r.Header.Get("Authorization"), " ")
	token = strings.TrimLeft(token, " ") // RFC 9110 allows several spaces.
	s.mu.Lock()
	user, ok := s.tokens[token]
	s.mu.Unlock()
	if !ok || !strings.EqualFold(scheme, "Bearer") {
		reply(w, http.StatusUnauthorized, map[string]string{"error": "invalid_token"})
		return
	}
	reply(w, http.StatusOK, map[string]string{"sub": user})
}

func reply(w http.ResponseWriter, status int, body map[string]string) {
	w.Header().Set("Content-Type", "application/json")
	w.Header().Set("Cache-Control", "no-store")
	w.WriteHeader(status)
	json.MarshalWrite(w, body) // An error means that the client is gone.
}

// verifiers are the code verifiers that RFC 7636 allows. Without this, a request with the challenge for an empty text would need no verifier.
var verifiers = regexp.MustCompile(`^[A-Za-z0-9._~-]{43,128}$`)

// challenge returns the code challenge for a verifier (RFC 7636, method S256).
func challenge(verifier string) string {
	sum := sha256.Sum256([]byte(verifier))
	return base64.RawURLEncoding.EncodeToString(sum[:])
}
