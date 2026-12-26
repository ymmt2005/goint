package syntax

import (
	"fmt"
	"strings"
	"unicode/utf8"
)

type tokenKind int

const (
	eof tokenKind = iota
	// ident is an identifier, and also a keyword that can be one.
	ident
	// keyword is a word that cannot be an identifier.
	keyword
	symbol
	number
	text
	doc
)

type token struct {
	kind     tokenKind
	text     string
	pos, end int
}

func (t token) String() string {
	switch t.kind {
	case eof:
		return "the end of the file"
	case doc:
		return "a comment with ///"
	case text:
		return t.text
	}
	return "'" + t.text + "'"
}

// keywords cannot be identifiers. For those with true, Quint has an error of its own.
var keywords = map[string]bool{
	"module": false, "const": false, "var": false, "assume": false, "type": false, "val": false, "def": false,
	"pure": false, "action": false, "run": false, "temporal": false, "nondet": false, "int": false, "str": false,
	"bool": false, "all": false, "any": false, "if": false, "else": false, "true": false, "false": false,
	"and": true, "or": true, "iff": true, "implies": true, "leadsTo": true, "match": true, "import": true, "export": true,
}

// symbols has the longer ones first.
var symbols = []string{
	"...", "::", "->", "=>", ">=", "<=", "!=", "==",
	"{", "}", "(", ")", "[", "]", ",", ";", ":", ".", "|", "'", "=", "+", "-", "*", "/", "%", "^", ">", "<", "_",
}

func isLetter(c byte) bool { return 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z' }
func isDigit(c byte) bool  { return '0' <= c && c <= '9' }
func isWord(c byte) bool   { return isLetter(c) || isDigit(c) || c == '_' }
func isHex(c byte) bool    { return isDigit(c) || 'a' <= c && c <= 'f' || 'A' <= c && c <= 'F' }

// scan splits a file into tokens. The last one is eof. After a mistake, it returns those before.
func scan(f *File, src string) ([]token, *Error) {
	f.lines = []int{0}
	for i := range len(src) {
		if src[i] == '\n' {
			f.lines = append(f.lines, i+1)
		}
	}
	fail := func(at, end int, format string, args ...any) *Error {
		return &Error{Span{Pos{f, at}, end}, "QNT000", fmt.Sprintf(format, args...)}
	}
	var out []token
	i := 0
	if strings.HasPrefix(src, "#!") {
		i = lineEnd(src, 0)
	}
	for i < len(src) {
		start, c := i, src[i]
		add := func(k tokenKind) { out = append(out, token{k, src[start:i], start, i}) }
		rest := src[i:]
		switch {
		case c == ' ' || c == '\t' || c == '\r' || c == '\n':
			i++
		case strings.HasPrefix(rest, "//"):
			i = lineEnd(src, i)
			f.comments = append(f.comments, [2]int{start, i})
			if strings.HasPrefix(rest, "///") {
				add(doc)
			}
		case strings.HasPrefix(rest, "/*"):
			n := strings.Index(rest[2:], "*/")
			if n < 0 {
				return out, fail(i, i+2, "this comment has no end")
			}
			i += n + 4
			f.comments = append(f.comments, [2]int{start, i})
		case c == '"':
			n := strings.IndexByte(rest[1:], '"')
			if n < 0 {
				return out, fail(i, i+1, "this string has no end")
			}
			i += n + 2
			add(text)
		case isDigit(c):
			i = numberEnd(src, i)
			add(number)
		case isLetter(c) || c == '_' && len(rest) > 1 && isWord(rest[1]):
			for i < len(src) && isWord(src[i]) {
				i++
			}
			if _, ok := keywords[src[start:i]]; ok {
				add(keyword)
			} else {
				add(ident)
			}
		default:
			for _, s := range symbols {
				if strings.HasPrefix(rest, s) {
					i += len(s)
					add(symbol)
					break
				}
			}
			if i == start {
				r, n := utf8.DecodeRuneInString(rest)
				return out, fail(i, i+n, "unexpected character %q", r)
			}
		}
	}
	return append(out, token{eof, "", len(src), len(src)}), nil
}

// lineEnd returns the offset of the end of the line, or of the file.
func lineEnd(src string, i int) int {
	if n := strings.IndexByte(src[i:], '\n'); n >= 0 {
		return i + n
	}
	return len(src)
}

// numberEnd returns the end of a number. A _ must be between two digits, and a number that
// starts with 0 is only 0, unless it is a hexadecimal one.
func numberEnd(src string, i int) int {
	is := isDigit
	if strings.HasPrefix(src[i:], "0x") && i+2 < len(src) && isHex(src[i+2]) {
		is = isHex
		i += 2
	} else if src[i] == '0' {
		return i + 1
	}
	for i++; i < len(src); i++ {
		if !is(src[i]) && (src[i] != '_' || i+1 >= len(src) || !is(src[i+1])) {
			break
		}
	}
	return i
}
