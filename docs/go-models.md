# Models in Go: a definition

**Status: an experiment.** goint does not have this, and it may never. This is a draft of the language, to decide about it before there is any code. What is still open is in [Decisions](#decisions).

**Since the first draft, goint has got much better at testing code against a spec in Quint**, so a part of the reason for this is gone. [What is left of it](#what-is-left-of-the-reason) compares the two as of goint 0.4.0.

A Go programmer who wants to check a design has to learn Quint first, and then has to connect the spec with the code. Both would be easier if the model were Go:

```go
// Pay takes a payment, and says whether the buyer has got a ticket. Without a seat, the buyer gets the money back.
func (s *Shop) Pay(buyer string) bool {
	spec.Require(s.Page[buyer] == Paying)
	s.Page[buyer] = Done
	if s.Sold >= Seats {
		return false
	}
	s.Sold++
	return true
}
```

goint would read the source, visit every state as it does for a spec in Quint, and then [make the same calls in the real code](#testing-real-code). The ideas are those of Quint: a state, steps that choose, and invariants. But this is **another language**. It has no
connection with the files and tools of Quint, and Quint does not say what is right here.

The definition has two forms. This document is for reading. [The one in Lean](../proofs/Goint/Model) is the exact one, and it can run. If the two do not agree, that is a mistake in one of them, and Lean does not decide which.

## Principles

- **A model is a Go program.** Go compiles it, `gopls` and `gofmt` work on it, and a test can run it.
- **It means what it means in Go.** goint never gives another answer than Go. It may refuse a model, or [stop with a mistake](#where-go-goes-on) where Go goes on.
- **What is not listed here is refused**, with the place in the source. Nothing is ignored, and nothing is taken for something similar.
- **Every step comes to an end.** A model can still have too many states, as with a number that always grows. Then goint stops at a limit, as for a spec.
- **No result depends on something that Go leaves open or makes random**, such as the order of a map. Only `spec.OneOf` and `spec.Any` choose, and goint takes all ways.

## An example

```go
package shop

import "github.com/ymmt2005/goint/spec"

type Page string

const (
	Choosing Page = "Choosing"
	Paying   Page = "Paying"
	Done     Page = "Done"
)

const Seats = 1

// Shop is the state.
type Shop struct {
	Sold int
	Page map[string]Page
}

func (s *Shop) Init() {
	s.Page = map[string]Page{"ann": Choosing, "bob": Choosing}
}

// Step says what the world tries.
func (s *Shop) Step() {
	buyer := spec.OneOf(spec.SetOf("ann", "bob"))
	spec.Any(
		func() { s.Choose(buyer) },
		func() { s.Pay(buyer) },
	)
}

// Choose lets a buyer go on to pay if there is a seat.
func (s *Shop) Choose(buyer string) {
	spec.Require(s.Page[buyer] == Choosing)
	spec.Require(s.Sold < Seats)
	s.Page[buyer] = Paying
}

// Here is Pay, as above.

// NeverOversold is an invariant.
func (s *Shop) NeverOversold() bool { return s.Sold <= Seats }
```

## Syntax

A model is one package, without its tests. The go command says which files belong to it. `go/parser` and `go/types` read them first, with the rules of Go for names, types, constants and unused variables. So whatever follows is only about programs that Go accepts. This grammar is a part of that of
[the Go specification](https://go.dev/ref/spec), and uses its names and its notation. What it does not define, such as `identifier`, `ConstDecl` and `ExpressionList`, is as there.

### Declarations and types

```ebnf
SourceFile   = PackageClause ";" [ ImportDecl ";" ] { TopLevelDecl ";" } .
                                                        // The only import is "github.com/ymmt2005/goint/spec".
TopLevelDecl = ConstDecl | TypeDecl | FunctionDecl .

TypeDecl     = "type" ( TypeSpec | "(" { TypeSpec ";" } ")" ) .
TypeSpec     = identifier Type .
Type         = "bool" | "int" | "string" | TypeName | StructType | MapType | SetType .
StructType   = "struct" "{" { IdentifierList Type ";" } "}" .
MapType      = "map" "[" Type "]" Type .
SetType      = "spec" "." "Set" "[" Type "]" .

FunctionDecl = "func" [ Receiver ] identifier Parameters [ Type ] Block .
Receiver     = "(" identifier [ "*" ] TypeName ")" .
Parameters   = "(" [ ParameterDecl { "," ParameterDecl } ] ")" .
ParameterDecl = IdentifierList Type .
```

There are no variables outside of functions, no type parameters, no embedded fields, and no fields with the name `_`.

### Statements

```ebnf
Block        = "{" { Statement ";" } "}" .
Statement    = VarDecl | ShortVarDecl | Assignment | IncDecStmt | IfStmt | SwitchStmt | ForStmt | ReturnStmt | Block
             | Call | Delete | Require | OneOf | Any .

VarDecl      = "var" IdentifierList ( Type [ "=" ExpressionList ] | "=" ExpressionList ) .
ShortVarDecl = IdentifierList ":=" ( ExpressionList | Lookup ) .
Assignment   = PlaceList ( "=" ( ExpressionList | Lookup ) | ( "+=" | "-=" | "*=" | "/=" | "%=" ) Expression ) .
Lookup       = Place "[" Expression "]" .                      // v, ok := m[k]
IncDecStmt   = Place ( "++" | "--" ) .
PlaceList    = Place { "," Place } .
Place        = identifier { "." identifier | "[" Expression "]" } .

IfStmt       = "if" [ SimpleStmt ";" ] Expression Block [ "else" ( IfStmt | Block ) ] .
SwitchStmt   = "switch" [ SimpleStmt ";" ] [ Expression ] "{" { SwitchCase ":" { Statement ";" } } "}" .
SwitchCase   = "case" ExpressionList | "default" .
SimpleStmt   = ShortVarDecl | Assignment | IncDecStmt .
ForStmt      = "for" [ identifier ":=" ] "range" Expression Block .   // The expression is an int.
ReturnStmt   = "return" [ Expression ] .

Delete       = "delete" "(" Place "," Expression ")" .
Require      = "spec.Require" "(" Expression ")" .
OneOf        = identifier ":=" "spec.OneOf" "(" Expression ")" .
Any          = "spec.Any" "(" [ Way { "," Way } ] ")" .
Way          = "func" "(" ")" Block | identifier "." identifier .     // s.Commit is func() { s.Commit() }
```

### Expressions

```ebnf
Expression   = UnaryExpr | Expression binary_op Expression .
binary_op    = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/" | "%" .
UnaryExpr    = PrimaryExpr | ( "!" | "-" ) UnaryExpr .
PrimaryExpr  = Constant | identifier | "(" Expression ")" | Literal | Call | Library
             | PrimaryExpr "." identifier | PrimaryExpr "[" Expression "]" .
Literal      = ( TypeName | MapType ) LiteralValue | "make" "(" MapType ")" .
Call         = [ PrimaryExpr "." ] identifier "(" [ ExpressionList ] ")" .
Library      = "len" "(" Expression ")" | "spec." identifier "(" ... ")" | PrimaryExpr "." identifier "(" ... ")" .
```

A `Constant` is any expression for which Go has a constant value of one of the types above. Go works it out. The order `<` and arithmetic are only for `int`.

`Library` is one of these, where s and t are of the type `spec.Set[T]`:

| Go | Value |
|---|---|
| `len(m)` | How many keys a map has |
| `spec.Keys(m)` | The set of its keys |
| `spec.SetOf(a, b)`, `spec.Below(n)` | A set of these elements, or of the numbers from 0 to n-1 |
| `s.Has(x)`, `s.Len()`, `s.Equal(t)`, `s.SubsetOf(t)` | As usual |
| `s.With(x)`, `s.Without(x)`, `s.Union(t)`, `s.Intersect(t)`, `s.Minus(t)` | Another set. s stays as it is |
| `spec.ForAll(s, f)`, `spec.Exists(s, f)` | Whether f is true for all elements, or for some |
| `spec.Filter(s, f)`, `spec.Map(s, f)` | The elements for which f is true, or the set of all results |

f is a function literal with one parameter.

## Rules

A program with this syntax is a model if it also follows these rules. Each of them is there for one of the principles.

**Names and types.** The grammar alone cannot say what a name is, so this rule is about what `go/types` finds:

- Each name stands for one of these: a constant, a type, a field, a function or a method of this package, a parameter or a local variable, `bool`, `int`, `string`, `true`, `false`, `iota`, `len`, `make`, `delete`, or something of the package `spec` that this document lists. So `nil`, `max`, `clear` and `panic` are not possible.
- Each variable, and each expression that is not a constant, has one of the types above, except for the receiver of the state. So a function is not a value, except as an argument of `Any`, `ForAll` and the relatives of `ForAll`.
- A type is not a function: there are no conversions, except in constants.
- A constant string is valid UTF-8.

**No recursion.** No function calls itself, directly or through others. With loops only over a number, everything comes to an end.

**Pure functions.** A function is *pure* if it neither assigns to the state nor deletes from it, and does not use `Require`, `OneOf`, `Any` or a call as a statement. Every other function is an **action**.

- An expression can only call pure functions. So it does not matter in which order Go evaluates the parts of an expression, which Go leaves open in some cases.
- An action can be called only as a statement. What it returns is lost there, but [a test sees it](#testing-real-code).
- A function literal for `ForAll` and its relatives is pure. It assigns only to its own variables, and deletes only from them.

**A map has one owner.** In Go, `b := a` makes two names for one map, and a write to one changes the other. A type *holds a map* if it is a map, or a struct with a field whose type holds a map. A value of such a type is never copied:

- It can be assigned, or be in a literal, only if it is new: `make`, or a literal of a map or a struct.
- An assignment of such a value has only one place on the left side.
- No parameter, result or value receiver has such a type, and `v, ok := m[k]` is not for maps of them.

A set does not hold a map. It never changes, so everybody can share it. Its elements, and the keys of a map, have a type that Go can compare with `==`, so there are no maps and no sets in them.

**There is one state.** Exactly one type has the methods `Init()` and `Step()`, and is a struct: the state. The name of this type appears only in its declaration and in receivers, as `*T`. So no variable, field or literal can be a second state. The receiver appears only in `s.Field` and `s.Method()`. No other type has methods with
a pointer receiver.

**Invariants.** Each exported pure method of the state without a parameter and with the result `bool` is one. There must be at least one. Such a method with a small letter is an error if nothing calls it, since it is most likely an invariant that nobody checks.

## Meaning

### Values

| Type | Values | Not set |
|---|---|---|
| `bool`, `string` | As in Go | `false`, `""` |
| `int` | The numbers of 64 bits, which are those of Go on all systems for which goint has a release | 0 |
| A struct | A value for each field | Each field is not set |
| `spec.Set[T]` | The finite sets of values of T | The empty set |
| `map[K]V` | The finite maps from K to V, and **nil** | nil |

nil is not the empty map: a write to nil is a mistake. Everything else treats them alike.

### Expressions

An expression has a value in a store, or it is a **mistake**. A **store** is the state and the local variables. An expression never changes the store. If a part that is evaluated is a mistake, so is the whole.

- `a && b` and `a || b` evaluate b only if a does not decide. All else evaluates all its parts.
- `+`, `-` and `*` are a mistake if the result is not an `int`. `/` rounds towards zero, and `%` has the sign of the left side. Both are a mistake if the right side is 0.
- `m[k]` is the value that is not set if m does not have the key, or is nil.
- A literal of a map is a mistake if it has a key twice.
- A call evaluates the arguments, and then runs the body with only these as local variables. Its value is what the body returns.
- `ForAll` and its relatives call f for every element, also if one of them decides already. So a mistake for one element is a mistake of the whole, and the order does not matter.

### What statements do

A statement in a store has a list of **ends**. Each end is one of these:

| End | |
|---|---|
| next(store) | The next statement follows |
| return(value, store) | The function returns |
| mistake | Go panics, or a number does not fit |

**The list is empty if the statement is not possible.** It has several ends if there is a choice. Most statements have exactly one:

| Statement | Ends |
|---|---|
| `a; b` | Those of b for each next(store) of a, and all other ends of a |
| `p, q = e, f` | First, all keys in p and q and then e and f get their values. Then the writes follow from left to right. So `i, m[i] = 1, 5` writes to the key that i had before |
| `x op= e`, `x++`, `x--` | As `x = x op e` and `x = x op 1` |
| `v, ok = m[k]` | As `v, ok = m[k], ` *whether m has the key k* |
| `var x T` | As `x = ` *the value that is not set* |
| `delete(m, k)` | m without the key. Nothing happens if m is nil |
| `if s; c { a } else { b }` | s, and then those of a or b |
| `switch s; v { case c, d: a; ... default: z }` | s. Then v gets its value once, also if there is no case. Then an `if` with `v == c \|\| v == d` follows for each case from the top, with z as the last `else`. Without v, the conditions are c and d |
| `for i := range n { a }` | n gets its value once. Then a runs for i = 0, ..., n-1, and not at all if n is negative. An assignment to i ends with the round. A return ends the loop |
| `return e` | return(value of e, store) |
| `f(e)` | Those of the body with only the arguments as local variables. A return becomes next, and the caller has its own variables again |

A write goes to a place such as `x.F[k].G[l]`. It is a mistake if the map of the last key is nil. An expression that is a mistake makes the statement one.

The package `spec` adds these:

| Statement | Ends |
|---|---|
| `spec.Require(c)` | next(store) if c is true. **None** if it is false |
| `x := spec.OneOf(s)` | next(store) for each element of s as x. None if s is empty |
| `spec.Any(f, g)` | Those of f and those of g. A return in f or g ends only this function, and the statement after the `Any` follows |

A mistake in one way is an end like the others. It stays there although another way is possible. After a `Require` that is false, nothing comes, so no mistake either.

### Models

A function **leads** from a state to the state of each of its ends, with next or return.

- The **initial states** are those to which `Init` leads from the state that is not set.
- A state is **reachable** if it is initial, or if `Step` leads to it from a reachable state.
- A model is **right** if there is an initial state, `Init` has no mistake, `Step` has none in any reachable state, and each invariant has the value true in each reachable state.

`[ok]` means that the model is right. A state in which no step is possible is no mistake. If no step is possible in any state, or if some action never is, goint warns, as it does for a spec: the model is right, but it most likely says less than its author thinks.

### Where Go goes on

In these cases, goint stops with a mistake, and Go goes on:

- A number does not fit in an `int`. Go goes on with a wrong one.
- A literal of a map has a key twice, as `map[int]int{x: 10, 1: 20}` if x is 1. Go refuses it for constants. Otherwise, one of the values wins, and the specification of Go does not say which.

Both can also run out of memory.

## Testing real code

The model and the real code are in one language and one module, so nothing has to translate names, types or values. This was the reason to have models in Go. [What is left of it](#what-is-left-of-the-reason) says how much it still counts.

**Step says what the world tries, and an action says what the system allows.** So a `Require` has a different meaning in the two:

| `Require(c)` is false | |
|---|---|
| In `Step`, before a call | This does not happen. It is a limit of the model, such as `s.Sent < 2`, and the test does not try it |
| In an action | **The real code must refuse it.** The test tries it, and expects an error and no change |

In Quint, both are conditions of an action, and the comment [`//goint:refuses`](https://ymmt2005.github.io/goint/choosing-histories.html#refusals-and-answers) says which ones the real code must refuse. Here, the place says it, so nobody can forget the comment. What an action returns is its answer, for which Quint needs `//goint:answer`.

Only one of the two possible mixups is loud. If a limit of the model is in an action, the test fails, since the real code does not refuse the call. But **if a rule of the system is in `Step`, no test tries it**, and nothing looks wrong. An `if` around a call and a smaller set for `OneOf` do the same as a `Require` there. So the test
lists the calls that some way of `Step` left out, for the author to look at, as goint does for conditions without the comment in Quint.

The test needs a type with a method for each action that `Step` calls. It has the same name, the same parameters and the same results, and an error at the end that says that the code refuses the call. One more method compares the real code with a state of the model:

```go
// real has the methods Choose and Pay of the real shop, which have the right form already.
type real struct{ *tickets.Shop }

func (r real) Same(want *shop.Shop) error { ... }

func TestShop(t *testing.T) {
	modeltest.Run(t, "../shop", func(t *testing.T) real { return real{&tickets.Shop{Seats: shop.Seats}} })
}
```

goint finds the runs, with the answer of the model and its state after each call. The test makes the same calls in the real code. After each call, the answer must be that of the model, and `Same` must find no difference. After a call that the model refuses, its state is the one before, also if the action has assigned something before its
`Require`.

**What a test tries.** goint chooses the runs as [for a spec in Quint](https://ymmt2005.github.io/goint/choosing-histories.html): each pair of facts about the state and the call with each action, a step that notices each mutant, and some steps more after that. A model in Go has the same kinds of values, except for a map that is nil, so hardly anything new is needed.
The limit for the steps and the random runs for a model that is too large are the same, too.

The first draft wanted **every call in every reachable state**, and an error if these are too many. [The pairs of facts have found as much](#which-runs-a-test-needs) with a small part of the steps. But only every call in every state is enough for Theorem 3, so a test could ask for it if the model is small.

**How the runs run.** They do not depend on each other, so they run in parallel. A test can use a part of the real system again for the next run, such as a server with its connections, if nothing of the last run stays in it.

**What the model must look like for this.** `Init` has exactly one end. `Step` has only `OneOf`, `Any`, `Require`, `if`, `switch`, local variables, and calls of actions. Each way through it has at most one call, and nothing after it. The actions are exported, and do not choose. What chance decides is an argument, so that the test can
make it happen.

**What a passing test says**, if it makes every call in every reachable state, is Theorem 3: for every sequence of calls that the world can make, and not only for those of the test, the real code gives the answers of the model, and `Same` finds no difference after them. This needs two assumptions about the real code, and no test can show them:

- States for which `Same` finds no difference to the same state of the model do the same from then on. A counter that `Same` does not compare is an example where this fails.
- What the real code does depends only on its state and the call. So chance, a clock and other goroutines may not change what a test sees. A test that sets the clock itself, as in [examples/login](../examples/login), is fine.

`Same` need not look at everything in the model, such as a variable that is there only for an invariant.

### Code that many goroutines use

Real code has a lock, its functions take a `context.Context`, and it calls something slow. It must not hold the lock during that call:

```go
// Buy sells a seat. It holds the seat while the buyer pays, but not the lock.
func (s *Shop) Buy(ctx context.Context, buyer string) error {
	if err := s.hold(buyer); err != nil { // Takes the lock for a moment. The error is ErrTwice or ErrSoldOut.
		return err
	}
	if err := s.Payments.Charge(ctx, buyer); err != nil {
		s.release(buyer)
		return fmt.Errorf("payment: %w", err)
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	s.orders[buyer] = Sold
	return nil
}
```

The model has no lock and no context. **What happens under the lock is one step, and a slow call is the border between two.** The end of the context is one more thing that the world can do:

```go
func (s *Shop) Step() {
	buyer := spec.OneOf(spec.SetOf("ann", "bob", "carl"))
	spec.Any(
		func() { s.Buy(buyer) },
		func() {
			// These happen only while the buyer pays.
			spec.Require(s.Orders[buyer] == Paying)
			spec.Any(
				func() { s.Pay(buyer, true) },
				func() { s.Pay(buyer, false) },
				func() { s.Cancel(buyer) },
			)
		},
	)
}

// Buy holds a seat, and asks for the payment.
func (s *Shop) Buy(buyer string) {
	spec.Require(s.Orders[buyer] == None)
	spec.Require(len(s.Orders) < Seats)
	s.Orders[buyer] = Paying
}

// Pay is the answer of the payment service.
func (s *Shop) Pay(buyer string, ok bool) Answer {
	if !ok {
		delete(s.Orders, buyer)
		return Declined
	}
	s.Orders[buyer] = Sold
	return Ticket
}

// Cancel is a buyer who goes away while paying.
func (s *Shop) Cancel(buyer string) Answer {
	delete(s.Orders, buyer)
	return Cancelled
}
```

In the test, the real `Buy` runs in a goroutine, and stops in a payment service that waits until the model says how the payment ends. `testing/synctest` of the standard library tells when the goroutine has come that far:

```go
func (r *real) Buy(buyer string) error {
	ctx, cancel := context.WithCancel(r.ctx)
	b := &buying{cancel, make(chan error), make(chan error, 1)}
	old := r.buying[buyer]
	r.buying[buyer] = b
	go func() { b.done <- r.shop.Buy(ctx, buyer) }()
	synctest.Wait() // Now Buy has returned, or waits for the payment.
	select {
	case err := <-b.done: // The shop has refused it.
		cancel()
		r.buying[buyer] = old
		return err
	default:
		return nil
	}
}

func (r *real) Cancel(buyer string) (model.Answer, error) {
	b := r.buying[buyer]
	b.cancel()
	return answer(<-b.done)
}
```

So the payments of several buyers overlap in every order, and each order gives the same result every time.

**This finds mistakes between steps, and not inside one.** The model makes one step after the other, so two calls never take the lock at the same moment, and Theorem 3 says nothing about that. A missing lock needs another test, in which many goroutines call the code at once, with `go test -race`. [The prototype](#a-shop-with-a-lock) needed both.

### What this does not have

- **Help to hold real code between two steps.** The test does it itself, as above. [The design](design.md#testing-code-against-a-spec) says why `mbt` has nothing for it.
- **Real code that may do one of several things.** The test would have to follow what it did.
- **All reasons for a refusal.** In Quint, a step has the reasons of each condition that forbids it, whatever their order. Here, the action ends at the first `Require` that is false, as Go would. If the real code looks at the conditions in another order, it gives another reason, and is still right.
  So a test can only see that the code refuses, and every error counts as that, also one from a broken connection. If the reason matters, let the action return it, and have no `Require` for it.

## What is proved, and what is not

| | In Lean | File |
|---|---|---|
| Values, sets and maps. Two sets with the same elements are the same value, if both have the order of `code` | `Value`, `set_ext` | [Value.lean](../proofs/Goint/Model/Value.lean) |
| Abstract syntax, and which functions are pure | `Stmt`, `Stmt.pure`, `Stmt.ok` | [Syntax.lean](../proofs/Goint/Model/Syntax.lean) |
| The meaning | `Expr.eval`, `Stmt.run`, `Model.Right` | [Semantics.lean](../proofs/Goint/Model/Semantics.lean) |
| **Theorem 1.** A pure body has exactly one end, and does not change the state | `pure_run` | [Search.lean](../proofs/Goint/Model/Search.lean) |
| **Theorem 2.** If a set of states has all that `Init` and `Step` lead to, and nothing is wrong in them, the model is right | `right_of_closed` | [Search.lean](../proofs/Goint/Model/Search.lean) |
| **Theorem 3.** What a passing test says | `tested` | [Test.lean](../proofs/Goint/Model/Test.lean) |
| The shop above is right, and facts about Go in which a mistake is likely | `tickets_right` | [Examples.lean](../proofs/Goint/Model/Examples.lean) |

That everything comes to an end needs no theorem, since Lean refuses a function if it cannot see this.

**These are open:**

- **The way from Go to Lean.** All mistakes that a review found in the first version of this document were here, and none in the meaning of the trees. So tests have to begin with the source of a model, and not with a tree.
- **That a map can be a value.** In Go it is a reference. The rule that a map has one owner is there so that nobody can see the difference. This needs a second definition, with references, and a proof that both give the same for each model.
- **The rules and the grammar are not in Lean**, except for the pure functions, and there without the last rule about function literals.
- **That Go does what this says.** The Go specification is prose, so only tests can show this. [One](../proofs/gofacts_test.go) asks Go for the facts in Examples.lean.
- **That every operator keeps the order of `code` in a set.** No answer of a model depends on it. But if one did not, goint would count a state twice.
- **That what happens under a lock is one step.** Theorem 3 takes this for granted, and the race detector can only find some cases in which it is false.
- **Theorem 3 is about machines in general.** That a model with the form above is one, and that the runs have all calls, is not proved.

### From Go to Lean

Lean begins with the abstract syntax, after `go/types`. Statements that are the same as others have no form of their own:

| Go | In Lean |
|---|---|
| A name | One variable for each declaration, so there are no scopes |
| A call | `call`, with the body of the function in it. The receiver of the state is `self` everywhere, and any other receiver is an argument |
| `switch v { ... }` | An assignment of v to a new variable, and then `ite` for each case |
| `x++`, `x op= e`, `v, ok = m[k]`, `>`, `>=`, `!=` | What they are the same as, see [What statements do](#what-statements-do) |
| `map[K]V{a: b, c: d}` | A `put` of each key into an empty map |
| `spec.Any(f, g)` | `any f (any g never)` |

### How goint would be tested

The reference is the definition in Lean, and not a second evaluator in Go. The sources of random models, right by construction, would go three ways, and all states and steps must be the same: through Lean, through goint, and through Go, which compiles the model and takes all ways of its choices.

## Why not let Go run the model?

Go could be the meaning, and not only agree with it: `OneOf` and `Any` can try all ways by running the compiled `Step` again and again. goint would read the source only for the rules. Then no translation could be wrong, and goint would have no copy of the rules of Go. This is the strongest alternative. What speaks for reading the
source:

- **The calls and their arguments** are needed for a trace and for the test of real code, and also which `Require` has failed. Compiled Go does not tell them.
- **Mistakes that Go hides**, such as a number that does not fit.
- **Speed.** Two-phase commit with 50,816 states took 3.6 s on one core as compiled Go, with states encoded by hand, and 0.1 s in the prototype on 16 cores. The program can also stay one file that needs no Go.

But running the compiled model is the only way to find out whether goint agrees with Go. So this should exist first, as the oracle for the tests, and it is fast enough for small models.

## Decisions

| Question | In this draft | Why, and what else is possible |
|---|---|---|
| A number that does not fit in an `int` | A mistake | A model that needs it is most likely wrong. To do as Go would be the simpler rule, but hides the mistake |
| A mistake in one way of an `Any`, although another is possible | A mistake of the model | goint does so for Quint, too |
| A loop over a set or a map | Refused. There are `ForAll`, `Exists`, `Filter` and `Map` | The order is random in Go. A loop could be allowed if goint could see that the order does not matter, but this is hard to explain |
| What an invariant is | Each exported pure method `func (s *S) Name() bool` | Nobody has to list them, but one with a small letter is not checked, without a word. A type `spec.Invariant` in place of `bool` would say it, but needs conversions |
| Lists | There are none | Slices share memory, as maps do. A type `spec.List[T]` that never changes would be like `spec.Set`. Models with queues need it, so it should come before a release |
| Choices inside an action | Allowed in a model, but not for a test | A test could follow what the real code did instead |
| Which runs a test makes | Those that goint chooses for Quint | Every call in every state would be enough for Theorem 3, but needs far more steps, and [found no more mistakes](#which-runs-a-test-needs) |
| Constants, such as the number of buyers | Go constants, so there is one size of a model | A small model for the test of real code and a larger one for the search need two sizes, and a variant is the same model with another constant. This should be settled before anything is built |
| Mutants | Comments next to the code that they change, as [in a spec](https://ymmt2005.github.io/goint/mutants.html), but all lines must begin with `//goint:` and a word | `gofmt` takes a mutant with `//@breaks`, `//@-` and `//@+` above a function apart: it moves these lines away from `//goint:mutant`. It leaves `//goint:breaks`, `//goint:old` and `//goint:new` as they are. Within a function, both forms work |

## Left out

These could come later, without a change for models that exist: `break` and `continue`, arrays, conversions, `+` and `<` for strings, other number types, several results, actions in other packages, observations, and temporal properties.

These are not planned: goroutines, channels, `select`, `defer`, `panic` and `recover`, pointers, interfaces, type parameters, other imports. **A model is not the real code.** What makes real code hard to check, such as locks and the network, does not belong in it.

## What a prototype has shown

A prototype, which is not in this repository, translates such models to [the core of goint](design.md#architecture), so the search, the traces and the choice of runs stay as they are. The numbers are from single runs.

**The states are right.** Two-phase commit with 6 managers has 50,816 states and 258,702 steps, and compiled Go finds the same ones. With 8 managers, the search takes 2.1 s, and 1.4 s for the spec in Quint.

**Rules that nobody had written down were wrong.** The prototype said nothing about a write to a nil map and about a division by zero whose result nobody uses, and it wrote `i, m[i] = 1, 5` to the wrong key. This showed only while writing this document. A review then found three more in the document itself: a key that is twice in a
literal, a `switch` without a case, and a second value of the type of the state.

**The connection with simple code is short.** For the shop in [the manual](../manual/examples/tickets), the test has 23 lines, without comments and empty lines, and the shop did not change. A model has about as many lines as a spec.

### What is left of the reason

When we made the prototype, a test through Quint needed a module only for its runs, with a variable `kind` that said which steps are different. For the shop, this was 25 lines, and 53 lines of Go. **goint 0.4.0 needs none of this.** It chooses the runs itself, and each step says which action it is, what it refuses and what it answers.

| The test of the shop, lines without comments and empty ones | Only for the test, in the model | In Go |
|---|--:|--:|
| A model in Go, with the prototype | 0 | 23 |
| Quint, goint 0.3 | 25 | 53 |
| Quint, goint 0.4.0 | 4 comments | 62 |
| Quint, if `mbt` called the methods by their names | 4 comments | 26 |

**So the short test does not come from the language.** It is short because `modeltest` calls the methods of the real code by the names of the actions, and compares the answers itself. The last line is a try with a function of 65 lines on top of the package [`mbt`](../mbt) as it is. It calls `Choose` for the action `choose`, in the same way.
It found the same bugs in the shop as the longer test. This function is an experiment as well, and nobody has decided to add it.

**For a larger system, the calls are not what takes the work.** The test of [examples/oauth/codeflow](../examples/oauth/codeflow) has 284 lines up to the end of `TestHistories`. 38 of them start the runs, choose the function for each step and check the refusals, 14 are the types of the data of the steps, and 26 those of the model.
The rest are the browsers, the server of the attacker, and the look at what the real code did. A model in Go needs them just the same.

What a model in Go still has, and Quint does not:

- **A Go programmer need not learn another language**, and has the editor, the formatter and the compiler already.
- **The test uses the types of the model.** In Quint, they are there twice, and the test fails if they differ.
- **Refusals and answers need no comments.**

What speaks against it has not changed: it is another language, and no other tool can check a model in it.

### Which runs a test needs

We planted 18 bugs in the code of the shop and of [the login server](../examples/login), and compared what notices them:

| The test covers | Found |
|---|--:|
| Each way through the source of the actions | 11 |
| Each of these with each argument | 14 |
| Every call in every state | 17 |
| What `kind` said in Quint, goint 0.3 | 17 |
| **What goint 0.4.0 chooses for Quint** | 17 |

All miss the same bug, in which a buyer who is done can choose again. In a shop with one seat, that seat is sold by then. So the code still refuses the call, but as "sold out" and not as "not on this page". Both are reasons to refuse it, so the code may say either. With two seats, every call in every state finds it, and so does goint 0.4.0. We have not tried this with `kind`.

[examples/oauth/codeflow](../examples/oauth/codeflow) tests a server and a client that talk over HTTP and TLS. Its design has 5,208 states. We planted 11 bugs in the server and the client. Two of them need something that never happens in this small model, so no rule can find them. These are the others:

| The test covers | Runs | Steps | Time | Found, of 9 |
|---|--:|--:|--:|--:|
| What `kind` said, goint 0.3 | 51 | 880 | 0.4 s | 8 |
| What the action reads | 1,060 | 12,466 | 0.7 s | 8 |
| Every call in every state | 6,444 | 118,996 | 3.7 s | 9 |
| **What goint 0.4.0 chooses** | 57 | 648 | 0.4 s | 9 |

One bug is a server that gives no code after three tokens. In the model, a new code has nothing to do with tokens, so a rule about what the action reads does not try this. The pairs of facts do, since the number of tokens is a fact.

goint 0.4.0 chooses by the states and the steps, and hardly looks at the source. So a model in Go with the same states should get about the same runs, but we have not tried this. The times are for 16 cores, and single runs. For the two rows in the middle, the runs were in parallel and shared a few servers. [The figures for larger systems](../oss/README.md) are about goint 0.4.0 with Quint only.

### A shop with a lock

We also built the shop that [many goroutines use](#code-that-many-goroutines-use). Its model has 19 states, and the test makes 102 calls. We planted bugs in the shop. The other test has 16 goroutines that buy at once, with the race detector, and we tried it only for some of them:

| Bug | With the model | 16 goroutines |
|---|---|---|
| It looks for a free seat, but holds none while the buyer pays | Found | Found |
| A payment that is declined keeps the seat | Found | Not tried |
| A payment that is cancelled keeps the seat | Found | Not tried |
| The payment ignores the context | Found | Not tried |
| It holds the lock during the payment | Found, but only since the test never ends | Not tried |
| No lock to hold a seat | **Not found** | Found |
| No lock to sell the seat | **Not found** | Found |
| It lets go of the lock between looking for a seat and holding it | **Not found** | Found |

**The connection is not short any more**: 90 lines, for 64 lines of real code and 51 of the model. Most of it is the payment service and the goroutines. A package for tests could have a part of that.

### What is not known

**Whether enough people want this.** What is left of the reason is mostly that a Go programmer need not learn Quint. No measurement can answer whether this is worth another language.

The first draft wanted to port `examples/oauth/codeflow` next, to see whether the connection also works with HTTP and an attacker. The figures above make this less urgent: most of that test does not depend on the language of the model. A port would still show whether the language is enough for such a design. It is the first thing to do if somebody wants to go on with this.
