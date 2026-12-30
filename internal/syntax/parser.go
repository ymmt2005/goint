package syntax

import (
	"fmt"
	"maps"
	"math/big"
	"os"
	"regexp"
	"slices"
	"strings"
)

// ParseFile reads a file. If the error is of the type Errors, the file is there, but has
// mistakes in it.
func ParseFile(path string) (*File, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return Parse(path, string(b))
}

// Parse reads source text. The path is only for positions. It returns Errors if the text has
// mistakes, with only the first one that is against the grammar.
func Parse(path, src string) (f *File, err error) {
	err = parse(path, src, func(p *parser) {
		for {
			docs := p.docs()
			if p.peek().kind == eof && len(p.file.Modules) > 0 && docs == "" {
				f = p.file
				return
			}
			p.file.Modules = append(p.file.Modules, p.module(docs))
		}
	})
	if err != nil {
		return nil, err
	}
	return f, nil
}

// ParseExpr reads a single expression.
func ParseExpr(path, src string) (e *Expr, err error) {
	err = parse(path, src, func(p *parser) {
		e = p.expr()
		if t := p.peek(); t.kind != eof {
			p.unexpected("the end")
		}
	})
	if err != nil {
		return nil, err
	}
	return e, nil
}

// SplitExprs splits a list of expressions at its commas. It leaves out the comments around them. Like Quint, it accepts a
// comma after the last one. If there is nothing between two commas, that one is empty.
func SplitExprs(path, src string) ([]string, error) {
	tokens, e := scan(&File{Path: path}, src)
	if e != nil {
		return nil, Errors{e}
	}
	var out []string
	depth, start, end := 0, -1, -1
	for _, t := range tokens {
		switch {
		case t.kind == doc:
			continue
		case t.kind == eof && start < 0:
			return out, nil
		case t.kind == eof || t.is(",") && depth == 0:
			one := ""
			if start >= 0 {
				one = src[start:end]
			}
			out = append(out, one)
			start = -1
			continue
		case t.is("(") || t.is("[") || t.is("{"):
			depth++
		case t.is(")") || t.is("]") || t.is("}"):
			depth--
		}
		if start < 0 {
			start = t.pos
		}
		end = t.end
	}
	return out, nil
}

// Comments returns the comments of a source. If there is a mistake in it, these are the ones before.
func Comments(src string) []string {
	f := &File{}
	_, _ = scan(f, src)
	var out []string
	for _, c := range f.comments {
		out = append(out, src[c[0]:c[1]])
	}
	return out
}

// Token is a word, a symbol, a number or a string. Pos and End are its range in the source.
type Token struct {
	Text     string
	Pos, End int
}

// Tokens returns the tokens of a source, without comments, and the ranges of all comments. If there is a mistake in it, these are the ones before.
func Tokens(src string) (tokens []Token, comments [][2]int, err error) {
	f := &File{Src: src}
	all, e := scan(f, src)
	for _, t := range all {
		if t.kind != doc && t.kind != eof {
			tokens = append(tokens, Token{t.text, t.pos, t.end})
		}
	}
	if e != nil {
		return tokens, f.comments, e
	}
	return tokens, f.comments, nil
}

func parse(path, src string, read func(p *parser)) (err error) {
	p := &parser{file: &File{Path: path, Src: src}, skip: map[int]bool{}, parens: map[int]bool{}}
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(*Error)
			if !ok {
				panic(r)
			}
			p.errors = append(p.errors, e)
		}
		if len(p.errors) > 0 {
			err = p.mistakes()
		}
	}()
	tokens, e := scan(p.file, src)
	if e != nil {
		panic(e)
	}
	p.tokens = tokens
	read(p)
	return nil
}

type parser struct {
	file   *File
	tokens []token
	at     int
	errors Errors
	// skip has the places of tokens that must not continue an expression. See let.
	skip map[int]bool
	// optional are the places in the current definition where a token continued an expression,
	// but could also start another one.
	optional []int
	// parens are the places of the parameters of definitions that can also belong to the expression after a definition without a body.
	parens map[int]bool
	// split are the definitions that were read without a body, since the reading with one failed.
	split []split
	// tries counts how often let read a definition again.
	tries int
	fresh int
}

// split is a definition that starts at an offset, and the mistake in the reading of it that got farthest.
type split struct {
	start int
	err   *Error
}

// mistakes returns the mistakes of the file. A definition with a mistake in its body can still make sense without the body, but then the text after it does
// not. So if there is a mistake in that text, the one in the body is the real one.
func (p *parser) mistakes() Errors {
	var out Errors
	for _, e := range p.errors {
		for i := 0; i < len(p.split); i++ {
			if s := p.split[i]; s.start <= e.Pos.Offset && e.Pos.Offset < s.err.Pos.Offset {
				e, i = s.err, -1
			}
		}
		if !slices.ContainsFunc(out, func(o *Error) bool { return o.Pos == e.Pos && o.Code == e.Code }) {
			out = append(out, e)
		}
	}
	return out
}

func (p *parser) peek() token        { return p.tokens[p.at] }
func (p *parser) peekAt(n int) token { return p.tokens[min(p.at+n, len(p.tokens)-1)] }

func (p *parser) next() token {
	t := p.peek()
	if t.kind != eof {
		p.at++
	}
	return t
}

// is reports whether the next token is this symbol or word.
func (p *parser) is(s string) bool { return p.peek().is(s) }

func (t token) is(s string) bool {
	return t.text == s && (t.kind == symbol || t.kind == keyword || t.kind == ident)
}

// accept takes the next token if it is this symbol or word.
func (p *parser) accept(s string) bool {
	if p.is(s) {
		p.at++
		return true
	}
	return false
}

func (p *parser) expect(s string) token {
	if !p.is(s) {
		p.unexpected("'" + s + "'")
	}
	return p.next()
}

// unexpected ends the parsing.
func (p *parser) unexpected(want string) {
	t := p.peek()
	panic(p.mistake(p.spanOf(t), "QNT000", "expected %s, but found %v", want, t))
}

func (p *parser) mistake(s Span, code, format string, args ...any) *Error {
	return &Error{s, code, fmt.Sprintf(format, args...)}
}

// report notes a mistake that is not against the grammar.
func (p *parser) report(s Span, code, format string, args ...any) {
	p.errors = append(p.errors, p.mistake(s, code, format, args...))
}

func (p *parser) spanOf(t token) Span { return Span{Pos{p.file, t.pos}, t.end} }

// from returns the span from an offset to the last token that was taken.
func (p *parser) from(start int) Span {
	return Span{Pos{p.file, start}, p.tokens[max(p.at-1, 0)].end}
}

// docs takes comments with /// and returns their text.
func (p *parser) docs() string {
	var lines []string
	for p.peek().kind == doc {
		t := strings.TrimSuffix(p.next().text, "\r")
		lines = append(lines, strings.TrimPrefix(strings.TrimPrefix(t, "///"), " "))
	}
	return strings.Join(lines, "\n")
}

func (p *parser) module(docs string) *Module {
	start := p.expect("module").pos
	m := &Module{Name: p.qualID(), Doc: docs}
	p.expect("{")
	for {
		docs := p.docs()
		if p.accept("}") {
			m.Span = p.from(start)
			return m
		}
		p.tries = 0
		ds := p.declaration()
		ds[len(ds)-1].Doc = docs
		m.Decls = append(m.Decls, ds...)
	}
}

// Names

// identifier takes a name without ::.
func (p *parser) identifier() string {
	t := p.peek()
	if t.kind == keyword && keywords[t.text] {
		p.report(p.spanOf(t), "QNT008", "Reserved keyword '%s' cannot be used as an identifier.", t.text)
	} else if t.kind != ident {
		p.unexpected("a name")
	}
	return p.next().text
}

func (p *parser) qualID() string {
	name := p.identifier()
	for p.accept("::") {
		name += "::" + p.identifier()
	}
	return name
}

// simpleID takes a name that must not have a ::.
func (p *parser) simpleID(what string) string {
	start := p.peek().pos
	name := p.qualID()
	if strings.Contains(name, "::") {
		p.report(p.from(start), "QNT008", "Identifiers in a %s cannot be qualified with '::'. Found %s.", what, name)
	}
	return name
}

func (p *parser) nameOrHole() string {
	if p.accept("_") {
		return "_"
	}
	return p.qualID()
}

// afterName returns how many tokens a name or a hole takes that starts n tokens from here,
// or 0 if there is none.
func (p *parser) afterName(n int) int {
	if p.peekAt(n).is("_") {
		return 1
	}
	size := 0
	for p.peekAt(n+size).kind == ident {
		size++
		if !p.peekAt(n + size).is("::") {
			return size
		}
		size++
	}
	return 0
}

// wordOperators can be called like a definition, although they are keywords.
var wordOperators = []string{"and", "or", "iff", "implies", "leadsTo"}

func isWordOperator(t token) bool { return t.kind == keyword && slices.Contains(wordOperators, t.text) }

// callName takes the name of a definition or of a call.
func (p *parser) callName() string {
	if isWordOperator(p.peek()) {
		return p.next().text
	}
	return p.qualID()
}

// Declarations

// declaration takes one declaration. Some stand for several definitions.
func (p *parser) declaration() []*Decl {
	start := p.peek().pos
	var d *Decl
	switch t := p.peek(); {
	case t.is("const"), t.is("var"):
		p.next()
		d = &Decl{Kind: DeclKind(t.text), Name: p.qualID()}
		p.expect(":")
		d.Type = p.typ()
	case t.is("assume"):
		p.next()
		d = &Decl{Kind: Assume, Name: p.nameOrHole()}
		p.expect("=")
		d.Expr = p.expr()
	case t.is("import"):
		d = p.importOrInstance()
	case t.is("export"):
		p.next()
		d = &Decl{Kind: Export, Module: p.qualID()}
		p.memberOrPrefix(d)
	case t.is("type"):
		return p.typeDef()
	case p.startsDefinition(), t.is("invariant"), t.is("observation"):
		return p.definition()
	default:
		p.unexpected("a declaration")
	}
	d.Span = p.from(start)
	return []*Decl{d}
}

// memberOrPrefix takes .name, .* or as name, if one of them is there.
func (p *parser) memberOrPrefix(d *Decl) {
	switch {
	case p.accept("."):
		if p.accept("*") {
			d.Member = "*"
		} else {
			d.Member = p.qualID()
		}
	case p.accept("as"):
		d.As = p.qualID()
	}
}

func (p *parser) importOrInstance() *Decl {
	p.expect("import")
	d := &Decl{Kind: Import, Module: p.qualID()}
	if p.accept("(") {
		d.Kind = Instance
		for {
			start := p.peek().pos
			o := Override{Name: p.qualID()}
			p.expect("=")
			o.Expr = p.expr()
			o.Span = p.from(start)
			d.Overrides = append(d.Overrides, o)
			if !p.accept(",") || p.is(")") {
				break
			}
		}
		p.expect(")")
		if p.accept(".") {
			p.expect("*")
			d.Member = "*"
		} else {
			p.expect("as")
			d.As = p.qualID()
		}
	} else {
		p.memberOrPrefix(d)
	}
	if p.is("from") {
		p.next()
		if p.peek().kind != text {
			p.unexpected("the name of a file in quotes")
		}
		d.From = unquote(p.next())
	}
	return d
}

func unquote(t token) string { return t.text[1 : len(t.text)-1] }

// startsDefinition reports whether a definition of an operator starts here.
func (p *parser) startsDefinition() bool {
	t := p.peek()
	if t.is("invariant") || t.is("observation") {
		// These are also names, and another name can follow one, as in val a = invariant b.
		n := p.afterName(1)
		if isWordOperator(p.peekAt(1)) {
			n = 1
		}
		return n > 0 && (p.peekAt(1+n).is("=") || p.peekAt(1+n).is(":"))
	}
	return slices.ContainsFunc([]string{"val", "def", "pure", "action", "run", "temporal", "nondet"}, t.is)
}

// definition takes a definition. A pattern on the left side gives one for the whole value,
// and then one for each name.
func (p *parser) definition() []*Decl {
	start := p.peek().pos
	d := &Decl{Kind: OpDef, Qualifier: p.next().text}
	if d.Qualifier == "pure" {
		if !p.is("val") && !p.is("def") {
			p.unexpected("'val' or 'def'")
		}
		d.Qualifier += p.next().text
	}
	if (d.Qualifier == "val" || d.Qualifier == "pureval") && (p.is("(") || p.is("{")) {
		return p.pattern(start, d)
	}
	d.Name = p.callName()
	var params []Param
	if p.is("(") && !p.stops() {
		// Without a body, it can also belong to the expression after the definition.
		p.parens[p.at] = true
		p.optional = append(p.optional, p.at)
		p.next()
		params = p.params()
	}
	typed := len(params) > 0 && params[0].Type != nil
	if typed {
		p.expect(":")
		result := p.typ()
		d.Type = &Type{Span: result.Span, Kind: OperType}
		for _, q := range params {
			d.Type.Args = append(d.Type.Args, q.Type)
		}
		d.Type.Args = append(d.Type.Args, result)
	} else if p.accept(":") {
		d.Type = p.typ()
	}
	if p.accept("=") {
		d.Expr = p.expr()
	} else {
		// Quint allows a definition without a body, for documentation.
		d.Expr = &Expr{Span: p.from(start), Kind: Bool, Bool: true}
	}
	p.accept(";")
	d.Span = p.from(start)
	if len(params) > 0 {
		d.Expr = &Expr{Span: d.Span, Kind: Lambda, Params: params, Qualifier: d.Qualifier, Body: d.Expr}
	}
	return []*Decl{d}
}

// params takes the parameters of a definition after the first parenthesis. Either all have
// a type, or none.
func (p *parser) params() []Param {
	var ps []Param
	for !p.is(")") {
		start := p.peek().pos
		q := Param{Name: p.nameOrHole()}
		if len(ps) == 0 && p.is(":") || len(ps) > 0 && ps[0].Type != nil {
			p.expect(":")
			q.Type = p.typ()
		}
		q.Span = p.from(start)
		ps = append(ps, q)
		if !p.accept(",") {
			break
		}
	}
	p.expect(")")
	return ps
}

// freshName returns a name that no source has.
func (p *parser) freshName(what string) string {
	p.fresh++
	return fmt.Sprintf("%s %d", what, p.fresh)
}

// pattern takes (a, b) = e or { a, b } = e.
func (p *parser) pattern(start int, whole *Decl) []*Decl {
	var names []string
	isTuple := p.accept("(")
	if isTuple {
		names = append(names, p.nameOrHole())
		p.expect(",")
		names = append(names, p.nameOrHole())
		for p.accept(",") {
			names = append(names, p.nameOrHole())
		}
		p.expect(")")
	} else {
		p.expect("{")
		names = append(names, p.simpleID("record field"))
		for p.accept(",") {
			names = append(names, p.simpleID("record field"))
		}
		p.expect("}")
	}
	p.expect("=")
	whole.Name, whole.Expr = p.freshName("pattern"), p.expr()
	p.accept(";")
	whole.Span = p.from(start)
	ds := []*Decl{whole}
	for i, name := range names {
		if name == "_" {
			continue
		}
		e := p.app(whole.Span, "field", p.name(whole.Span, whole.Name), &Expr{Span: whole.Span, Kind: Str, Name: name})
		if isTuple {
			e = p.item(whole.Span, whole.Name, i)
		}
		ds = append(ds, &Decl{Span: whole.Span, Kind: OpDef, Qualifier: whole.Qualifier, Name: name, Expr: e})
	}
	return ds
}

// typeDef takes a definition of a type. A sum type also gives a definition for each variant.
func (p *parser) typeDef() []*Decl {
	start := p.expect("type").pos
	d := &Decl{Kind: TypeDef, Name: p.qualID()}
	if p.accept("[") {
		for {
			t := p.peek()
			if t.kind != ident || isUpper(t.text[0]) || isSoftKeyword(t.text) {
				p.unexpected("a type variable, which starts with a small letter")
			}
			d.TypeParams = append(d.TypeParams, p.next().text)
			if !p.accept(",") {
				break
			}
		}
		p.expect("]")
	}
	done := func() { d.Span = p.from(start) }
	if len(d.TypeParams) == 0 && !p.is("=") {
		done()
		p.checkTypeName(d)
		return []*Decl{d}
	}
	p.expect("=")
	if !p.startsSum() {
		d.Type = p.typ()
		done()
		p.checkTypeName(d)
		p.checkTypeParams(d)
		return []*Decl{d}
	}

	bar := p.accept("|")
	d.Type = &Type{Kind: SumType}
	typeStart := p.peek().pos
	var spans []Span
	for {
		start := p.peek().pos
		f := Field{Name: p.simpleID("variant label")}
		if p.accept("(") {
			f.Type = p.typ()
			p.expect(")")
		} else {
			f.Type, f.Bare = &Type{Span: p.from(start), Kind: TupleType}, true
		}
		d.Type.Fields = append(d.Type.Fields, f)
		spans = append(spans, p.from(start))
		if !p.accept("|") {
			break
		}
	}
	d.Type.Span = p.from(typeStart)
	done()
	if fs := d.Type.Fields; len(fs) == 1 && fs[0].Bare && !bar {
		// type T = A is another name for A. With a | before the A, it is a sum type.
		d.Type = &Type{Span: d.Type.Span, Kind: TypeName, Name: fs[0].Name}
		return []*Decl{d}
	}
	p.checkTypeParams(d)
	ds := []*Decl{d}
	for i, f := range d.Type.Fields {
		ds = append(ds, p.constructor(d, f, spans[i]))
	}
	return ds
}

// startsSum reports whether the right side of a type definition is a sum type. A name alone
// counts as one, too.
func (p *parser) startsSum() bool {
	if p.is("|") {
		return true
	}
	n := p.afterName(0)
	if n == 0 || p.is("_") {
		return false
	}
	t := p.peekAt(n)
	return !t.is("->") && !t.is("=>") && !t.is("[")
}

func isUpper(c byte) bool { return 'A' <= c && c <= 'Z' }

// isSoftKeyword reports whether a word has a meaning of its own in some places, although it
// can be a name.
func isSoftKeyword(s string) bool {
	return slices.Contains([]string{"from", "as", "Set", "List", "invariant", "observation"}, s)
}

func (p *parser) constructor(t *Decl, f Field, s Span) *Decl {
	result := &Type{Span: s, Kind: TypeName, Name: t.Name}
	if len(t.TypeParams) > 0 {
		result.Kind = AppType
		for _, v := range t.TypeParams {
			result.Args = append(result.Args, &Type{Span: s, Kind: TypeVar, Name: v})
		}
	}
	label := &Expr{Span: s, Kind: Str, Name: f.Name}
	if f.Bare {
		return &Decl{Span: s, Kind: OpDef, Qualifier: "val", Name: f.Name, Type: result, Expr: p.app(s, "variant", label, p.app(s, "Tup"))}
	}
	param := "__" + f.Name + "Param"
	return &Decl{
		Span: s, Kind: OpDef, Qualifier: "def", Name: f.Name,
		Type: &Type{Span: s, Kind: OperType, Args: []*Type{f.Type, result}},
		Expr: &Expr{
			Span: s, Kind: Lambda, Qualifier: "def", Params: []Param{{Span: s, Name: param}},
			Body: p.app(s, "variant", label, p.name(s, param)),
		},
	}
}

func (p *parser) checkTypeName(d *Decl) {
	if c := d.Name[strings.LastIndex("::"+d.Name, "::")]; 'a' <= c && c <= 'z' {
		p.report(d.Span, "QNT007", "type names must start with an uppercase letter")
	}
}

// checkTypeParams checks that a type has no variables but the parameters.
func (p *parser) checkTypeParams(d *Decl) {
	var unbound []string
	check := func(name string) {
		if name != "" && !slices.Contains(d.TypeParams, name) && !slices.Contains(unbound, name) {
			unbound = append(unbound, name)
		}
	}
	var visit func(t *Type)
	visit = func(t *Type) {
		if t.Kind == TypeVar {
			check(t.Name)
		}
		check(t.Rest)
		for _, a := range t.Args {
			visit(a)
		}
		for _, f := range t.Fields {
			visit(f.Type)
		}
	}
	visit(d.Type)
	if len(unbound) > 0 {
		vars := strings.Join(unbound, ", ")
		p.report(d.Span, "QNT014", "the type variables %s are unbound. To fix it, write type %s[%s]", vars, d.Name, vars)
	}
}

// Types

// typ takes a type. The arrow -> binds closer than =>, and both to the right.
func (p *parser) typ() *Type {
	start := p.peek().pos
	t := p.mapType()
	if p.accept("=>") {
		r := p.typ()
		return &Type{Span: p.from(start), Kind: OperType, Args: []*Type{t, r}}
	}
	return t
}

func (p *parser) mapType() *Type {
	start := p.peek().pos
	t := p.simpleType()
	if p.accept("->") {
		r := p.mapType()
		return &Type{Span: p.from(start), Kind: MapType, Args: []*Type{t, r}}
	}
	return t
}

func (p *parser) simpleType() *Type {
	first := p.peek()
	start := first.pos
	done := func(t *Type) *Type {
		t.Span = p.from(start)
		return t
	}
	switch {
	case first.is("int"), first.is("bool"), first.is("str"):
		p.next()
		return done(&Type{Kind: TypeKind(first.text)})
	case (first.is("Set") || first.is("List")) && p.peekAt(1).is("["):
		p.next()
		p.next()
		t := &Type{Kind: SetType, Args: []*Type{p.typ()}}
		if first.is("List") {
			t.Kind = ListType
		}
		p.expect("]")
		return done(t)
	case first.is("{"):
		p.next()
		return done(p.row())
	case first.is("("):
		p.next()
		if p.is(",") && p.peekAt(1).is(")") && p.peekAt(2).is("=>") {
			// Quint allows this comma, too.
			p.next()
		}
		args, comma := p.types(")")
		p.expect(")")
		if p.accept("=>") {
			return done(&Type{Kind: OperType, Args: append(args, p.typ())})
		}
		if len(args) == 1 {
			if comma {
				p.unexpected("'=>'")
			}
			return args[0]
		}
		return done(&Type{Kind: TupleType, Args: args})
	}
	if first.kind != ident {
		p.unexpected("a type")
	}
	name := p.qualID()
	switch {
	case p.accept("["):
		args, _ := p.types("")
		p.expect("]")
		t := done(&Type{Kind: AppType, Name: name, Args: args})
		if name == "Map" && len(args) == 2 {
			p.report(t.Span, "QNT015", "Use '%v -> %v' instead of 'Map[%v, %v]' for map types", args[0], args[1], args[0], args[1])
			t.Kind, t.Name = MapType, ""
		}
		return t
	case p.is("("):
		p.next()
		args, _ := p.types("")
		p.expect(")")
		t := done(&Type{Kind: AppType, Name: name, Args: args})
		p.report(t.Span, "QNT009", "Use square brackets instead of parenthesis for type application: %v", t)
		return t
	case !isUpper(name[0]) && !strings.Contains(name, "::") && !isSoftKeyword(name):
		return done(&Type{Kind: TypeVar, Name: name})
	}
	return done(&Type{Kind: TypeName, Name: name})
}

// types takes types with commas between them. If end is not empty, there can be none, and
// a comma after the last one. The result comma says whether that was there.
func (p *parser) types(end string) (ts []*Type, comma bool) {
	for end == "" || !p.is(end) {
		ts = append(ts, p.typ())
		if comma = p.accept(","); !comma {
			break
		}
	}
	return ts, comma
}

// row takes the rest of a record type after the {.
func (p *parser) row() *Type {
	t := &Type{Kind: RecType}
	for !p.is("}") && !p.is("|") {
		name := p.simpleID("record")
		p.expect(":")
		t.Fields = append(t.Fields, Field{Name: name, Type: p.typ()})
		if !p.accept(",") {
			break
		}
		if p.is("|") {
			p.unexpected("a name")
		}
	}
	if p.accept("|") {
		t.Rest = p.identifier()
	}
	p.expect("}")
	return t
}

// Expressions

func (p *parser) app(s Span, op string, args ...*Expr) *Expr {
	return &Expr{Span: s, Kind: App, Name: op, Args: args}
}

func (p *parser) name(s Span, name string) *Expr { return &Expr{Span: s, Kind: Name, Name: name} }

// item returns the element of a tuple at an index from 0.
func (p *parser) item(s Span, tuple string, i int) *Expr {
	return p.app(s, "item", p.name(s, tuple), &Expr{Span: s, Kind: Int, Int: big.NewInt(int64(i) + 1)})
}

// infix is an operator between two expressions. A higher level binds closer.
type infix struct {
	op    string
	level int
	right bool
}

const (
	levelUnary  = 11
	levelAssign = 7
)

// infixes has the levels in the order of the grammar of Quint. Its assignment is above and,
// so x' = a and b is (x' = a) and b.
var infixes = map[string]infix{
	"^": {"ipow", 12, true},
	"*": {"imul", 10, false}, "/": {"idiv", 10, false}, "%": {"imod", 10, false},
	"+": {"iadd", 9, false}, "-": {"isub", 9, false},
	">": {"igt", 8, false}, "<": {"ilt", 8, false}, ">=": {"igte", 8, false}, "<=": {"ilte", 8, false},
	"!=": {"neq", 8, false}, "==": {"eq", 8, false},
	"=":   {"eq", 6, false},
	"and": {"and", 5, false}, "or": {"or", 4, false}, "iff": {"iff", 3, false},
	"leadsTo": {"leadsTo", 2, false}, "implies": {"implies", 1, false},
	"->": {"Tup", 0, false},
}

func (p *parser) expr() *Expr { return p.level(0) }

// level takes an expression whose infix operators have at least this level.
func (p *parser) level(least int) *Expr {
	start := p.peek().pos
	e := p.operand()
	for {
		e = p.suffixes(start, e)
		t := p.peek()
		in, ok := infixes[t.text]
		if !ok || t.kind != symbol && t.kind != keyword || in.level < least || p.stops() {
			return e
		}
		if t.is("-") || isWordOperator(t) && (p.peekAt(1).is("(") || p.peekAt(1).is("{")) {
			p.optional = append(p.optional, p.at)
		}
		p.next()
		if t.is("=") {
			p.report(p.spanOf(t), "QNT006", "unexpected '=', did you mean '=='?")
		}
		next := in.level + 1
		if in.right {
			next = in.level
		}
		r := p.level(next)
		e = p.app(p.from(start), in.op, e, r)
	}
}

// stops reports whether the next token must not continue the expression.
func (p *parser) stops() bool { return p.skip[p.at] }

var tupleItem = regexp.MustCompile(`^_([1-9][0-9]?)$`)

// suffixes takes what binds closest: .name, .name(...) and [...].
func (p *parser) suffixes(start int, e *Expr) *Expr {
	for !p.stops() {
		switch {
		case p.accept("."):
			at := p.peek()
			name := p.callName()
			if p.is("(") && !p.stops() {
				p.optional = append(p.optional, p.at)
				p.next()
				args := []*Expr{e}
				if !p.is(")") {
					args = append(args, p.expr())
					for p.accept(",") {
						args = append(args, p.expr())
					}
				}
				p.expect(")")
				e = p.call(start, name, args)
				continue
			}
			s := Span{Pos{p.file, at.pos}, p.from(start).End}
			if m := tupleItem.FindStringSubmatch(name); m != nil {
				i, _ := new(big.Int).SetString(m[1], 10)
				e = p.app(p.from(start), "item", e, &Expr{Span: s, Kind: Int, Int: i})
			} else {
				e = p.app(p.from(start), "field", e, &Expr{Span: s, Kind: Str, Name: name})
			}
		case p.is("["):
			p.optional = append(p.optional, p.at)
			p.next()
			i := p.expr()
			p.expect("]")
			e = p.app(p.from(start), "nth", e, i)
		default:
			return e
		}
	}
	return e
}

// call makes a call. q::debug also gets the text of its argument.
func (p *parser) call(start int, name string, args []*Expr) *Expr {
	s := p.from(start)
	if name == "q::debug" && len(args) == 1 {
		var b strings.Builder
		for _, t := range p.tokens {
			if s.Pos.Offset <= t.pos && t.end <= s.End {
				b.WriteString(t.text)
			}
		}
		args = []*Expr{{Span: s, Kind: Str, Name: b.String()}, args[0]}
	}
	return p.app(s, name, args...)
}

// exprs takes expressions with commas between them up to a closing symbol.
func (p *parser) exprs(end string) []*Expr {
	var es []*Expr
	for !p.is(end) {
		es = append(es, p.expr())
		if !p.accept(",") {
			break
		}
	}
	p.expect(end)
	return es
}

// arguments takes those of a call after the first parenthesis. Quint also allows f(,).
func (p *parser) arguments() []*Expr {
	if p.is(",") && p.peekAt(1).is(")") {
		p.next()
	}
	return p.exprs(")")
}

// block takes { a, b }, with at least one expression.
func (p *parser) block() []*Expr {
	p.expect("{")
	if p.is("}") {
		p.unexpected("an expression")
	}
	return p.exprs("}")
}

func (p *parser) operand() *Expr {
	t := p.peek()
	start := t.pos
	switch t.kind {
	case number:
		p.next()
		i, _ := new(big.Int).SetString(strings.ReplaceAll(t.text, "_", ""), 0)
		return &Expr{Span: p.from(start), Kind: Int, Int: i}
	case text:
		p.next()
		return &Expr{Span: p.from(start), Kind: Str, Name: unquote(t)}
	case keyword:
		return p.keywordOperand(t)
	case ident:
		if p.startsDefinition() {
			return p.let()
		}
		if p.peekAt(p.afterName(0)).is("=>") {
			return p.lambda()
		}
		name := p.qualID()
		switch {
		case p.is("(") && !p.stops():
			p.optional = append(p.optional, p.at)
			p.next()
			return p.call(start, name, p.arguments())
		case p.is("'"):
			at := p.from(start)
			p.next()
			p.expect("=")
			// This includes one more level than the comparisons, which is that of the = itself.
			e := p.level(levelAssign)
			return p.app(p.from(start), "assign", p.name(at, name), e)
		}
		return p.name(p.from(start), name)
	case symbol:
		return p.symbolOperand(t)
	}
	p.unexpected("an expression")
	return nil
}

func (p *parser) keywordOperand(t token) *Expr {
	start := t.pos
	switch {
	case t.text == "true" || t.text == "false":
		p.next()
		return &Expr{Span: p.from(start), Kind: Bool, Bool: t.text == "true"}
	case isWordOperator(t):
		p.next()
		if p.is("(") {
			p.next()
			return p.call(start, t.text, p.arguments())
		}
		if t.text != "and" && t.text != "or" {
			p.unexpected("'('")
		}
		es := p.block()
		return p.app(p.from(start), t.text, es...)
	case t.text == "all" || t.text == "any":
		p.next()
		es := p.block()
		return p.app(p.from(start), map[string]string{"all": "actionAll", "any": "actionAny"}[t.text], es...)
	case t.text == "if":
		p.next()
		p.expect("(")
		c := p.expr()
		p.expect(")")
		yes := p.expr()
		p.expect("else")
		no := p.expr()
		return p.app(p.from(start), "ite", c, yes, no)
	case t.text == "match":
		return p.match()
	case p.startsDefinition():
		return p.let()
	}
	p.unexpected("an expression")
	return nil
}

func (p *parser) symbolOperand(t token) *Expr {
	start := t.pos
	switch t.text {
	case "-":
		p.next()
		e := p.level(levelUnary)
		return p.app(p.from(start), "iuminus", e)
	case "_":
		if p.peekAt(1).is("=>") {
			return p.lambda()
		}
	case "(":
		if p.startsLambda() {
			return p.lambda()
		}
		p.next()
		if p.accept(")") {
			return p.app(p.from(start), "Tup")
		}
		e := p.expr()
		if p.accept(")") {
			return e
		}
		p.expect(",")
		if p.is(")") {
			p.unexpected("an expression")
		}
		es := p.exprs(")")
		return p.app(p.from(start), "Tup", append([]*Expr{e}, es...)...)
	case "[":
		p.next()
		if p.accept(",") {
			p.expect("]")
			return p.app(p.from(start), "List")
		}
		es := p.exprs("]")
		return p.app(p.from(start), "List", es...)
	case "{":
		if n := p.afterName(1); p.peekAt(1).is("...") || n > 0 && p.peekAt(1+n).is(":") {
			return p.record()
		}
		p.next()
		e := p.expr()
		p.expect("}")
		return e
	}
	p.unexpected("an expression")
	return nil
}

// startsLambda reports whether a ( starts the parameters of a lambda.
func (p *parser) startsLambda() bool {
	n, depth := 1, 1
	if p.peekAt(1).is("(") {
		n, depth = 2, 2
	}
	for {
		size := p.afterName(n)
		if size == 0 {
			return false
		}
		if n += size; !p.peekAt(n).is(",") {
			break
		}
		n++
	}
	for range depth {
		if !p.peekAt(n).is(")") {
			return false
		}
		n++
	}
	return p.peekAt(n).is("=>")
}

// lambda takes x => e, (x, y) => e, or ((x, y)) => e, which takes a tuple apart.
func (p *parser) lambda() *Expr {
	start := p.peek().pos
	var params []Param
	one := func() {
		start := p.peek().pos
		name := p.nameOrHole()
		params = append(params, Param{Span: p.from(start), Name: name})
	}
	tuple := false
	if p.accept("(") {
		tuple = p.accept("(")
		one()
		for p.accept(",") {
			one()
		}
		p.expect(")")
		if tuple {
			if len(params) < 2 {
				p.unexpected("a pattern with at least two names")
			}
			p.expect(")")
		}
	} else {
		one()
	}
	p.expect("=>")
	body := p.expr()
	s := p.from(start)
	if tuple {
		whole := p.freshName("tuple")
		for i, q := range params {
			d := &Decl{Span: q.Span, Kind: OpDef, Qualifier: "pureval", Name: q.Name, Expr: p.item(q.Span, whole, i)}
			body = &Expr{Span: s, Kind: Let, Def: d, Body: body}
		}
		params = []Param{{Span: s, Name: whole}}
	}
	return &Expr{Span: s, Kind: Lambda, Qualifier: "def", Params: params, Body: body}
}

func (p *parser) record() *Expr {
	start := p.expect("{").pos
	var spread *Expr
	var fields []*Expr
	var seen, twice []string
	for !p.is("}") {
		at := p.peek().pos
		if p.accept("...") {
			e := p.expr()
			if spread != nil {
				p.report(p.from(at), "QNT012", "... may be used once in { ...record, <fields> }")
			}
			spread = e
		} else {
			name := p.simpleID("record")
			if slices.Contains(seen, name) && !slices.Contains(twice, name) {
				twice = append(twice, name)
			}
			seen = append(seen, name)
			s := p.from(at)
			p.expect(":")
			fields = append(fields, &Expr{Span: s, Kind: Str, Name: name}, p.expr())
		}
		if !p.accept(",") {
			break
		}
	}
	p.expect("}")
	s := p.from(start)
	if len(twice) > 0 {
		p.report(s, "QNT016", "%s cannot be defined more than once", strings.Join(twice, ", "))
	}
	if spread == nil {
		return p.app(s, "Rec", fields...)
	}
	for f := range slices.Chunk(fields, 2) {
		spread = p.app(s, "with", spread, f[0], f[1])
	}
	return spread
}

// match takes match e { | A(x) => e | _ => e }. It becomes a call of matchVariant with a
// label and a lambda for each case.
func (p *parser) match() *Expr {
	start := p.expect("match").pos
	args := []*Expr{p.expr()}
	p.expect("{")
	p.accept("|")
	for {
		at := p.peek().pos
		label, param := "_", "_"
		if !p.accept("_") {
			label = p.simpleID("variant label")
			if p.accept("(") {
				if !p.accept("_") {
					param = p.simpleID("match case parameter")
				}
				p.expect(")")
			}
		}
		head := p.from(at)
		p.expect("=>")
		body := p.expr()
		s := p.from(at)
		args = append(args, &Expr{Span: head, Kind: Str, Name: label},
			&Expr{Span: s, Kind: Lambda, Qualifier: "def", Params: []Param{{Span: head, Name: param}}, Body: body})
		if !p.accept("|") {
			break
		}
	}
	p.expect("}")
	return p.app(p.from(start), "matchVariant", args...)
}

// let takes a definition and the expression after it.
//
// Nothing has to be between them. So in
//
//	val a = b
//	and { a, c }
//
// the word and could also continue the expression b. Quint takes the first reading that
// works, where continuing comes before stopping. So does this.
func (p *parser) let() *Expr {
	start := p.peek().pos
	ds := p.definitionBeforeExpr()
	body := p.expr()
	s := p.from(start)
	if d := ds[0]; d.Qualifier == "invariant" || d.Qualifier == "observation" {
		p.report(d.Span, "QNT017", "'%s' definitions must be at the top level of a module", d.Qualifier)
	}
	for _, d := range append(ds[1:len(ds):len(ds)], ds[0]) {
		body = &Expr{Span: s, Kind: Let, Def: d, Body: body}
	}
	return body
}

// maxTries limits the search for a reading of a declaration, which may have a mistake.
const maxTries = 100000

func (p *parser) definitionBeforeExpr() []*Decl {
	first, before, errors, skip := p.at, len(p.optional), len(p.errors), p.skip
	defer func() { p.skip = skip }()
	var worst *Error
	for {
		ds, err := p.tryDefinition()
		if err == nil {
			for at := range p.skip {
				if at > first && p.parens[at] {
					p.split = append(p.split, split{p.tokens[first].pos, worst})
					break
				}
			}
			p.optional = p.optional[:before]
			return ds
		}
		// The reading that got farthest says best what is wrong.
		if worst == nil || err.Pos.Offset > worst.Pos.Offset {
			worst = err
		}
		p.tries++
		if len(p.optional) == before || p.tries > maxTries {
			p.optional = p.optional[:before]
			panic(worst)
		}
		// Stop at the last place that is still open, and try everything after it again.
		stop := p.optional[len(p.optional)-1]
		next := maps.Clone(skip)
		for at := range p.skip {
			if at < stop {
				next[at] = true
			}
		}
		next[stop] = true
		p.skip = next
		p.at, p.optional, p.errors = first, p.optional[:before], p.errors[:errors]
	}
}

// tryDefinition takes a definition that has an expression after it.
func (p *parser) tryDefinition() (ds []*Decl, err *Error) {
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(*Error)
			if !ok {
				panic(r)
			}
			err = e
		}
	}()
	ds = p.definition()
	if !p.startsExpr() {
		p.unexpected("an expression after the definition")
	}
	return ds, nil
}

// startsExpr reports whether the next token can start an expression.
func (p *parser) startsExpr() bool {
	t := p.peek()
	switch t.kind {
	case number, text, ident:
		return true
	case symbol:
		return slices.Contains([]string{"-", "_", "(", "[", "{"}, t.text)
	case keyword:
		if isWordOperator(t) {
			next := p.peekAt(1)
			return next.is("(") || next.is("{") && (t.text == "and" || t.text == "or")
		}
		return p.startsDefinition() ||
			slices.Contains([]string{"true", "false", "all", "any", "if", "match"}, t.text)
	}
	return false
}
