package main

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/ymmt2005/goint/internal/value"
)

// parse reads a value as Quint prints it.
func parse(s string) (v value.Value, err error) {
	p := &parser{rest: s}
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(parseError)
			if !ok {
				panic(r)
			}
			err = e
		}
	}()
	v = p.value()
	if p.skip(); p.rest != "" {
		p.fail("the end")
	}
	return v, nil
}

type parseError string

func (e parseError) Error() string { return string(e) }

type parser struct{ rest string }

func (p *parser) fail(want string) {
	panic(parseError(fmt.Sprintf("want %s, and get %.60q", want, p.rest)))
}

func (p *parser) skip() { p.rest = strings.TrimLeft(p.rest, " \n") }

func (p *parser) eat(token string) bool {
	p.skip()
	rest, ok := strings.CutPrefix(p.rest, token)
	p.rest = rest
	return ok
}

func (p *parser) must(token string) {
	if !p.eat(token) {
		p.fail(token)
	}
}

// word returns the longest start of the text that has only these characters.
func (p *parser) word(chars string) string {
	p.skip()
	end := len(p.rest) - len(strings.TrimLeft(p.rest, chars))
	w := p.rest[:end]
	p.rest = p.rest[end:]
	return w
}

func (p *parser) list(closing string, read func()) {
	for !p.eat(closing) {
		read()
		if !p.eat(",") {
			p.must(closing)
			return
		}
	}
}

func (p *parser) values(closing string) []value.Value {
	var vs []value.Value
	p.list(closing, func() { vs = append(vs, p.value()) })
	return vs
}

const (
	digits  = "0123456789"
	letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_" + digits
)

func (p *parser) value() value.Value {
	switch {
	case p.eat(`"`):
		s, rest, ok := strings.Cut(p.rest, `"`)
		if !ok {
			p.fail("a closing quote")
		}
		p.rest = rest
		return value.NewStr(s)
	case p.eat("("):
		return value.NewTuple(p.values(")")...)
	case p.eat("["):
		return value.NewList(p.values("]")...)
	case p.eat("{"):
		fields := map[string]value.Value{}
		var names []string
		p.list("}", func() {
			name := p.word(letters)
			p.must(":")
			names = append(names, name)
			fields[name] = p.value()
		})
		shape := value.ShapeOf(names...)
		var vals []value.Value
		for _, n := range shape.Names() {
			vals = append(vals, fields[n])
		}
		return value.NewRecord(shape, vals)
	}
	sign := ""
	if p.eat("-") {
		sign = "-"
	}
	if d := p.word(digits); d != "" {
		i, _ := new(big.Int).SetString(sign+d, 10)
		return value.FromBig(i)
	}
	switch name := p.word(letters); name {
	case "":
		p.fail("a value")
	case "true", "false":
		return value.Bool(name == "true")
	case "Set":
		p.must("(")
		return value.NewSet(p.values(")")...)
	case "Map":
		p.must("(")
		var keys, vals []value.Value
		p.list(")", func() {
			keys = append(keys, p.value())
			p.must("->")
			vals = append(vals, p.value())
		})
		return value.NewMap(keys, vals)
	default:
		if p.eat("(") {
			v := p.value()
			p.must(")")
			return value.NewVariant(name, v)
		}
		return value.NewVariant(name, value.Unit)
	}
	return nil
}
