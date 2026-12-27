package specgen

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"strings"
)

// grammar has the rules of the grammar of Quint 0.35.1, Quint.g4, without the ones that only report a mistake. A rule has one line. Words in
// quotes are tokens, ( ) group, | separates choices, and ? * + repeat what is before them, as in the original.
const grammar = `
modules    : HASHBANG? module+
module     : DOC* 'module' qualId '{' item* '}'
item       : DOC | 'const' qualId ':' type | 'var' qualId ':' type | 'assume' hole '=' expr | instance | operDef | typeDef | import | export
operDef    : qualifier callName '(' hole ':' type (',' hole ':' type)* ','? ')' ':' type ('=' expr)? ';'? | qualifier callName ('(' (hole (',' hole)* ','?)? ')')? (':' type)? ('=' expr)? ';'? | 'val' pattern '=' expr ';'? | 'pure' 'val' pattern '=' expr ';'?
typeDef    : 'type' qualId | 'type' typeHead '=' '|'? variant ('|' variant)* | 'type' typeHead '=' type
typeHead   : qualId ('[' LOW (',' LOW)* ']')?
variant    : identifier ('(' type ')')?
qualifier  : 'val' | 'def' | 'pure' 'val' | 'pure' 'def' | 'action' | 'run' | 'temporal' | 'nondet' | 'invariant' | 'observation'
import     : 'import' qualId '.' star ('from' STRING)? | 'import' qualId ('as' qualId)? ('from' STRING)?
export     : 'export' qualId '.' star | 'export' qualId ('as' qualId)?
instance   : 'import' qualId '(' qualId '=' expr (',' qualId '=' expr)* ','? ')' '.' '*' ('from' STRING)? | 'import' qualId '(' qualId '=' expr (',' qualId '=' expr)* ','? ')' 'as' qualId ('from' STRING)?
type       : type '->' type | type '=>' type | '(' (type (',' type)*)? ','? ')' '=>' type | 'Set' '[' type ']' | 'List' '[' type ']' | '(' ')' | '(' type ',' type (',' type)* ','? ')' | '{' row? '}' | 'int' | 'str' | 'bool' | LOW | qualId | '(' type ')' | typeName '[' type (',' type)* ']'
row        : identifier ':' type (',' identifier ':' type)* (',' | '|' identifier)? | '|' identifier
expr       : expr '.' dotName ('(' (expr (',' expr)*)? ')')? | lambda | callName '(' (expr (',' expr)*)? ','? ')' | expr '[' expr ']' | expr '^' expr | '-' expr | expr '*' expr | expr '/' expr | expr '%' expr | expr '+' expr | expr '-' expr | expr '>' expr | expr '<' expr | expr '>=' expr | expr '<=' expr | expr '!=' expr | expr '==' expr | qualId ''' '=' expr | 'and' block | expr 'and' expr | 'or' block | expr 'or' expr | expr 'iff' expr | expr 'leadsTo' expr | expr 'implies' expr | match | 'all' block | 'any' block | qualId | INT | 'true' | 'false' | STRING | '(' expr ',' expr (',' expr)* ','? ')' | '(' ')' | expr '->' expr | '{' field (',' field)* ','? '}' | '[' (expr (',' expr)*)? ','? ']' | 'if' '(' expr ')' expr 'else' expr | operDef expr | '(' expr ')' | '{' expr '}'
block      : '{' expr (',' expr)* ','? '}'
match      : 'match' expr '{' '|'? case ('|' case)* '}'
case       : identifier ('(' (identifier | '_') ')')? '=>' expr | '_' '=>' expr
lambda     : hole '=>' expr | '(' hole (',' hole)* ')' '=>' expr | '(' '(' hole (',' hole)+ ')' ')' '=>' expr
hole       : '_' | qualId
pattern    : '(' hole (',' hole)+ ')' | '{' identifier (',' identifier)* '}'
star       : '*' | qualId
field      : identifier ':' expr | '...' expr
callName   : 'and' | 'or' | 'iff' | 'implies' | 'leadsTo' | 'Set' | 'List' | qualId
dotName    : 'and' | 'or' | 'iff' | 'implies' | 'leadsTo' | qualId
qualId     : identifier ('::' identifier)*
identifier : LOW | UP | 'from' | 'as' | 'Set' | 'List' | 'invariant' | 'observation'
typeName   : LOW | UP | identifier '::' identifier
`

// samples are texts for the tokens that have many.
var samples = map[string][]string{
	"STRING":   {`"a b"`, `""`, `"x//y"`, `"'"`, `"/* c"`},
	"INT":      {"0", "7", "12", "1_000", "0x1F", "0xa_b", "18446744073709551616"},
	"LOW":      {"a", "b", "x_1", "_u", "f", "allx", "notes", "iffy", "_1", "int8", "matches"},
	"UP":       {"A", "Foo", "B_2", "Setx", "Lists"},
	"HASHBANG": {"#!/usr/bin/env quint\n"},
	"DOC":      {"/// doc\n", "/// a \"b\n"},
}

// term is a part of a rule: a token, the name of a rule or of samples, or choices.
type term struct {
	token, name string
	choices     [][]*term
	// repeat is ?, *, + or 0.
	repeat byte
}

var rules = readGrammar()

var grammarToken = regexp.MustCompile(`'''|'[^']+'|\w+|[()|?*+]`)

func readGrammar() map[string][][]*term {
	out := map[string][][]*term{}
	for line := range strings.Lines(strings.TrimSpace(grammar)) {
		name, text, _ := strings.Cut(line, ":")
		tokens := grammarToken.FindAllString(text, -1)
		var choices func() [][]*term
		choices = func() [][]*term {
			all := [][]*term{nil}
			for len(tokens) > 0 {
				t := tokens[0]
				tokens = tokens[1:]
				last := &all[len(all)-1]
				switch {
				case t == ")":
					return all
				case t == "(":
					*last = append(*last, &term{choices: choices()})
				case t == "|":
					all = append(all, nil)
				case t == "?" || t == "*" || t == "+":
					(*last)[len(*last)-1].repeat = t[0]
				case t[0] == '\'':
					*last = append(*last, &term{token: t[1 : len(t)-1]})
				default:
					*last = append(*last, &term{name: t})
				}
			}
			return all
		}
		out[strings.TrimSpace(name)] = choices()
	}
	return out
}

// depths has how deep the smallest sentence of each rule is.
var depths = func() map[string]int {
	out := map[string]int{}
	for name := range rules {
		out[name] = 1000
	}
	for range rules {
		for name, choices := range rules {
			for _, c := range choices {
				out[name] = min(out[name], 1+depthOf(out, c))
			}
		}
	}
	return out
}()

func depthOf(depths map[string]int, terms []*term) int {
	d := 0
	for _, t := range terms {
		switch {
		case t.repeat == '?' || t.repeat == '*':
		case t.choices != nil:
			least := 1000
			for _, c := range t.choices {
				least = min(least, depthOf(depths, c))
			}
			d = max(d, least)
		default:
			// Samples have the depth 0.
			d = max(d, depths[t.name])
		}
	}
	return d
}

// Choice is one of the choices of a rule of the grammar.
type Choice struct {
	Rule   string
	Number int
}

// Choices returns those of all rules.
func Choices() []Choice {
	var out []Choice
	for name, choices := range rules {
		for i := range choices {
			out = append(out, Choice{name, i})
		}
	}
	return out
}

type speaker struct {
	*rand.Rand
	tokens []string
	used   map[Choice]bool
}

func (s *speaker) say(terms []*term, depth int) {
	for _, t := range terms {
		n := 1
		if t.repeat != 0 {
			one := &term{token: t.token, name: t.name, choices: t.choices}
			fits := depthOf(depths, []*term{one}) < depth
			if t.repeat != '+' {
				n = 0
			}
			for most := map[byte]int{'?': 1, '*': 3, '+': 3}[t.repeat]; fits && n < most && s.IntN(5) < 2; {
				n++
			}
		}
		for range n {
			switch {
			case t.token != "":
				s.tokens = append(s.tokens, t.token)
			case t.choices != nil:
				s.choose("", t.choices, depth)
			case samples[t.name] != nil:
				s.tokens = append(s.tokens, samples[t.name][s.IntN(len(samples[t.name]))])
			default:
				s.choose(t.name, rules[t.name], depth-1)
			}
		}
	}
}

func (s *speaker) choose(rule string, choices [][]*term, depth int) {
	least := 1000
	for _, c := range choices {
		least = min(least, depthOf(depths, c))
	}
	var fit []int
	for i, c := range choices {
		if d := depthOf(depths, c); d <= max(depth, least) && !(rule == "expr" && depth > 2 && d <= 2 && s.IntN(5) > 0) {
			fit = append(fit, i)
		}
	}
	if len(fit) == 0 {
		s.choose(rule, choices, 2)
		return
	}
	i := fit[s.IntN(len(fit))]
	if rule != "" {
		s.used[Choice{rule, i}] = true
	}
	s.say(choices[i], depth)
}

var (
	wordEnd   = regexp.MustCompile(`\w$`)
	wordStart = regexp.MustCompile(`^\w`)
	signEnd   = regexp.MustCompile(`[=<>!\-+*/.:|#]$`)
	signStart = regexp.MustCompile(`^[=<>!\-+*/.:|#]`)
)

// text writes the tokens with few or many spaces and comments.
func (s *speaker) text() string {
	var b strings.Builder
	last := ""
	one := func(spaces ...string) { b.WriteString(spaces[s.IntN(len(spaces))]) }
	for i, t := range s.tokens {
		switch {
		case i == 0:
		case strings.HasPrefix(t, "///"):
			b.WriteString("\n")
		case wordEnd.MatchString(last) && wordStart.MatchString(t):
			one(" ", " ", "\n", "/* c */", " // c\n", "\r\n\t")
		case signEnd.MatchString(last) && signStart.MatchString(t):
			b.WriteString(" ")
		default:
			one(" ", " ", " ", "", "\n")
		}
		b.WriteString(t)
		last = t
	}
	return b.String()
}

// Sentence writes a random text that the grammar allows, and returns the choices of the rules in it. Most sentences are an expression in a
// module. If damaged is true, one or two tokens are not where they were.
func Sentence(seed uint64, damaged bool) (text string, used map[Choice]bool) {
	s := &speaker{Rand: rand.New(rand.NewPCG(seed, 2))}
	for len(s.tokens) < 4 || len(s.tokens) > 120 {
		s.tokens, s.used = nil, map[Choice]bool{}
		if s.IntN(3) == 0 {
			s.choose("modules", rules["modules"], 8+s.IntN(6))
			continue
		}
		s.tokens = []string{"module", "m", "{", "val", "a", "="}
		s.choose("expr", rules["expr"], 3+s.IntN(4))
		s.tokens = append(s.tokens, "}")
	}
	if damaged {
		for range 1 + s.IntN(2) {
			i, k := s.IntN(len(s.tokens)), s.IntN(len(s.tokens))
			switch s.IntN(4) {
			case 0:
				s.tokens = append(s.tokens[:i:i], s.tokens[i+1:]...)
			case 1:
				s.tokens = append(s.tokens[:i+1:i+1], s.tokens[i:]...)
			case 2:
				s.tokens[i], s.tokens[k] = s.tokens[k], s.tokens[i]
			case 3:
				s.tokens[i] = append(marks, "::", "...", "-", "not", "pure", "if")[s.IntN(len(marks)+6)]
			}
		}
	}
	return s.text(), s.used
}

func (c Choice) String() string { return fmt.Sprintf("%s %d", c.Rule, c.Number+1) }
