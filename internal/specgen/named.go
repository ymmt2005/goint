package specgen

import (
	"fmt"
	"math/rand/v2"
	"strings"
)

// Named is a random temporal property that is written twice. One text has definitions, parameters and lambdas, in the module and inside expressions. In the other one, the expression of each name is written out,
// and that must mean the same.
type Named struct{ named, plain string }

// Text writes the spec with one of the two texts, as the property p.
func (n *Named) Text(plain bool) string {
	if plain {
		return n.plain
	}
	return n.named
}

// twice is an expression in both texts.
type twice struct{ named, plain string }

// sort says what an expression is, and so where it can stand.
type sort int

const (
	number    sort = iota // an integer in a state
	condition             // a Boolean in a state
	act                   // an action
	possible              // a Boolean in a state that can have enabled in it, so it cannot be in an action
	later                 // an integer that can read the next state, too
	step                  // a Boolean about a step
	formula               // a temporal formula
)

// fits reports whether an expression can stand where one of another sort should be.
func (s sort) fits(where sort) bool {
	switch where {
	case later:
		return s == number || s == later
	case step:
		return s == condition || s == possible || s == act || s == step
	case formula:
		return s == condition || s == possible || s == formula
	case possible:
		return s == condition || s == possible
	}
	return s == where
}

// known is a name with its expression.
type known struct {
	sort sort
	twice
}

type namer struct {
	*rand.Rand
	// partial says that some values can be missing.
	partial bool
	// module has the definitions of the module.
	module []string
	names  int
}

const namedModule = `module main {
  type Option = Some(int) | None
  var x: int
  var y: int
  action init = all { x' = 0, y' = 0 }
  action up = all { x < 3, x' = x + 1, y' = y }
  action back = all { x == 3, x' = 0, y' = 1 - y }
  action swap = all { x < 2, x' = y, y' = x % 2 }
  action step = any { up, back, swap }
  val vars = (x, y)
  val sum = x + y
  pure def parity(n) = 0.to(3).fold(n, (a, i) => a + i % 2)
  def small(a, b) = a + b < x + 2
  temporal apply(f, p) = f(p)
  temporal applyAgain(f, p) = apply(f, p)
`

// NewNamed writes a property. With partial, some of its conditions can have no value in some states.
func NewNamed(seed uint64, depth int, partial bool) *Named {
	g := &namer{Rand: rand.New(rand.NewPCG(seed, 7)), partial: partial}
	// The first part makes it a temporal property in any case.
	p := join("(always(x < 9) and %s)", g.write(formula, depth, nil, false))
	return &Named{named: g.text(p.named), plain: (&namer{}).text(p.plain)}
}

// NewSame writes a spec with a condition on a step in both ways, and a property p that says that they are the same in every step. So it must hold.
func NewSame(seed uint64, depth int, partial bool) string {
	g := &namer{Rand: rand.New(rand.NewPCG(seed, 8)), partial: partial}
	c := g.write(step, depth, nil, false)
	return g.text(fmt.Sprintf("always((%s iff %s).orKeep(vars))", c.named, c.plain))
}

// text writes the spec with a property.
func (g *namer) text(p string) string {
	return namedModule + strings.Join(g.module, "") + "  temporal p = " + p + "\n}\n"
}

func (g *namer) name() string {
	g.names++
	return fmt.Sprintf("n%d_", g.names)
}

// place stands for a parameter in the text with everything written out, until its argument is there.
func place(name string) string { return "«" + name + "»" }

func both(text string) twice { return twice{text, text} }

// join puts expressions into a format.
func join(format string, parts ...twice) twice {
	named, plain := make([]any, len(parts)), make([]any, len(parts))
	for i, p := range parts {
		named[i], plain[i] = p.named, p.plain
	}
	return twice{fmt.Sprintf(format, named...), fmt.Sprintf(format, plain...)}
}

// write returns an expression. around are the names that it can use, and inAction says that it is inside an action, where nothing can be temporal.
func (g *namer) write(s sort, depth int, around []known, inAction bool) twice {
	var fit []known
	for _, k := range around {
		if k.sort.fits(s) {
			fit = append(fit, k)
		}
	}
	if len(fit) > 0 && g.IntN(3) == 0 {
		k := fit[g.IntN(len(fit))]
		return twice{k.named, "(" + k.plain + ")"}
	}
	switch {
	case depth <= 0:
		return g.short(s)
	case g.IntN(4) == 0:
		return g.behindName(s, depth, around, inAction)
	}
	of := func(s sort) twice { return g.write(s, depth-1, around, inAction || s == act) }
	// each has an operator with a parameter that is an integer.
	each := func(format string, s sort) twice {
		n := g.name()
		body := g.write(s, depth-1, with(around, known{number, both(n)}), inAction || s == act)
		return join(strings.ReplaceAll(format, "@", n), body)
	}
	match := func(s sort) twice {
		is, some, n := of(condition), of(number), g.name()
		body := g.write(s, depth-1, with(around, known{number, both(n)}), inAction || s == act)
		return join("match (if (%s) Some(%s) else None) { | Some("+n+") => %s | None => %s }", is, some, body, of(s))
	}
	switch s {
	case number:
		switch g.IntN(8) {
		case 0:
			return join("(%s + %s)", of(number), of(number))
		case 1:
			return join("(%s - %s)", of(number), of(number))
		case 2:
			return join("(if (%s) %s else %s)", of(condition), of(number), of(number))
		case 3:
			return join("parity(%s)", of(number))
		case 4:
			return each("Set(0, 1, y).fold(0, (sum_, @) => sum_ + %s)", number)
		case 5:
			return match(number)
		case 6:
			if g.partial {
				return join("[0, 1, 2, 3, 4][%s]", of(number))
			}
		}
	case condition:
		switch g.IntN(7) {
		case 0:
			return join("(%s < %s)", of(number), of(number))
		case 1:
			return join("(%s == %s)", of(number), of(number))
		case 2:
			return join("(%s and %s)", of(condition), of(condition))
		case 3:
			return join("not(%s)", of(condition))
		case 4:
			return each("Set(0, 1, x).exists(@ => %s)", condition)
		case 5:
			return join("small(%s, %s)", of(number), of(number))
		}
	case possible:
		switch g.IntN(8) {
		case 0:
			return join("(%s and %s)", of(possible), of(possible))
		case 1:
			return join("not(%s)", of(possible))
		case 2:
			return each("Set(0, 1, x).exists(@ => %s)", possible)
		case 3:
			return join("(%s == %s)", of(possible), of(condition))
		}
		return join("enabled(%s)", of(act))
	case act:
		switch g.IntN(8) {
		case 0:
			return join("all { %s, %s }", g.write(condition, depth-1, around, true), of(act))
		case 1:
			return join("any { %s, %s }", of(act), of(act))
		case 2:
			return join("(if (%s) %s else %s)", g.write(condition, depth-1, around, true), of(act), of(act))
		case 3:
			// A parameter alone is no action for the check of the types.
			return each("{ nondet @ = Set(0, 1, x).oneOf() all { @ >= 0, %s } }", act)
		case 4, 5:
			return join("all { x' = %s, y' = %s }", g.write(number, depth-1, around, true), g.write(number, depth-1, around, true))
		case 6:
			if inAction {
				return match(act)
			}
		}
	case later:
		switch g.IntN(5) {
		case 0, 1:
			return join("next(%s)", of(number))
		case 2:
			return join("(%s + %s)", of(later), of(later))
		case 3:
			return join("parity(%s)", of(later))
		}
		return of(number)
	case step:
		switch g.IntN(10) {
		case 0:
			return join("(%s <= %s)", of(later), of(later))
		case 1:
			return join("(%s == %s)", of(later), of(later))
		case 2:
			return join("(%s and %s)", of(step), of(step))
		case 3:
			return join("(%s or %s)", of(step), of(step))
		case 4:
			return join("not(%s)", of(step))
		case 5:
			return each("Set(0, 1, x).exists(@ => %s)", step)
		case 6:
			return join("small(%s, %s)", of(later), of(later))
		case 7:
			// Both parts must update the same variables, also if nothing uses this.
			part := func() twice { return join("(%s == %s)", of(later), of(later)) }
			if g.IntN(2) == 0 {
				part = func() twice { return of(act) }
			}
			return join("(if (%s) %s else %s)", of(step), part(), part())
		case 8:
			return of(possible)
		}
		return of(act)
	case formula:
		vars := []twice{both("x"), both("(x, y)"), {"vars", "(x, y)"}}[g.IntN(3)]
		switch g.IntN(15) {
		case 0, 1:
			return join("always(%s)", of(formula))
		case 2:
			return join("eventually(%s)", of(formula))
		case 3:
			return join("(%s and %s)", of(formula), of(formula))
		case 4:
			return join("(%s implies %s)", of(formula), of(formula))
		case 5:
			return join("not(%s)", of(formula))
		case 6:
			return join("(%s iff %s)", of(formula), of(formula))
		case 7, 8:
			return join("always(%s.orKeep(%s))", of(step), vars)
		case 9:
			return join("eventually(%s.mustChange(%s))", of(step), vars)
		case 10:
			return join("weakFair(%s, %s)", of(act), vars)
		case 11:
			return join("strongFair(%s, %s)", of(act), vars)
		case 12:
			return each("Set(0, 2)."+[]string{"forall", "exists"}[g.IntN(2)]+"(@ => %s)", formula)
		case 13:
			return of(possible)
		}
		return join("(if (%s) %s else %s)", of(formula), of(formula), of(formula))
	}
	return g.short(s)
}

func with(around []known, k known) []known { return append(around[:len(around):len(around)], k) }

// short returns an expression without others in it.
func (g *namer) short(s sort) twice {
	one := func(of ...twice) twice { return of[g.IntN(len(of))] }
	n := func() twice {
		return one(both("x"), both("y"), twice{"sum", "(x + y)"}, both(fmt.Sprint(g.IntN(4))))
	}
	switch s {
	case number:
		return n()
	case later:
		return one(n(), both("next(x)"))
	case act:
		return one(both("up"), both("back"), both("step"))
	case step:
		return one(both("up"), both("(next(x) > x)"), both("(next(y) == y)"))
	case possible:
		return join("enabled(%s)", g.short(act))
	}
	return join("(x == %s)", both(fmt.Sprint(g.IntN(4))))
}

// behindName returns an expression that has a part of it behind a name.
func (g *namer) behindName(s sort, depth int, around []known, inAction bool) twice {
	sorts := []sort{number, condition}
	switch {
	case inAction, s <= condition:
	case s == possible:
		sorts = append(sorts, act, possible)
	case s == formula:
		sorts = append(sorts, act, possible, formula)
	case s == later, s == step:
		sorts = append(sorts, act, possible, later, step)
	}
	qualifier := "temporal"
	switch {
	case s <= condition:
		qualifier = "def"
	case inAction:
		qualifier = "action"
	}
	// argument returns a parameter and what is there for it.
	argument := func() (known, twice) {
		of := sorts[g.IntN(len(sorts))]
		n := g.name()
		return known{of, twice{n, place(n)}}, g.write(of, depth-1, around, inAction || of == act)
	}
	put := func(plain string, p known, argument twice) string {
		return strings.ReplaceAll(plain, p.plain, "("+argument.plain+")")
	}
	switch kind := g.IntN(4); {
	case kind == 0:
		// a definition inside an expression
		p, is := argument()
		how := "temporal"
		switch {
		case p.sort <= condition:
			how = "val"
		case p.sort == act:
			how = "action"
		}
		body := g.write(s, depth-1, with(around, known{p.sort, twice{p.named, is.plain}}), inAction)
		return twice{fmt.Sprintf("{ %s %s = %s  %s }", how, p.named, is.named, body.named), body.plain}
	case kind == 1:
		// an operator inside an expression
		n := g.name()
		p, is := argument()
		body := g.write(s, depth-1, with(around, p), inAction)
		return twice{fmt.Sprintf("{ %s %s(%s) = %s  %s(%s) }", qualifier, n, p.named, body.named, n, is.named), put(body.plain, p, is)}
	case kind == 2 && !inAction && s > condition:
		// apply is a temporal definition.
		p, is := argument()
		body := g.write(s, depth-1, with(around, p), inAction)
		apply := []string{"apply", "applyAgain"}[g.IntN(2)]
		return twice{fmt.Sprintf("%s(%s => %s, %s)", apply, p.named, body.named, is.named), put(body.plain, p, is)}
	}
	// a definition of the module
	var parameters []known
	var names, arguments []string
	var is []twice
	for range 1 + g.IntN(2) {
		p, a := argument()
		parameters, is = append(parameters, p), append(is, a)
		names, arguments = append(names, p.named), append(arguments, a.named)
	}
	body, n := g.write(s, depth-1, parameters, inAction), g.name()
	g.module = append(g.module, fmt.Sprintf("  %s %s(%s) = %s\n", qualifier, n, strings.Join(names, ", "), body.named))
	plain := body.plain
	for i, p := range parameters {
		plain = put(plain, p, is[i])
	}
	return twice{fmt.Sprintf("%s(%s)", n, strings.Join(arguments, ", ")), plain}
}
