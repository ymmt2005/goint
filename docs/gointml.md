# GointML: models in Go

**GointML is the modeling language of goint. A model in it is ordinary Go**: a subset of Go with a small package. "ML" has nothing to do with machine learning.

**Status: an experiment.** goint does not have this, and it may never. This is a draft of the language, to decide about it before goint has any code for it. What is still open is in [Decisions](#decisions).

A Go programmer who wants to check a design has to learn Quint first, and then has to connect the spec with the code. What if the model were Go?

```go
// Pay takes a payment, and says whether the buyer has got a ticket. Without a seat, the buyer gets the money back.
func (s *Shop) Pay(buyer string) bool {
	spec.RefuseIf(s.Page.At(buyer) != Paying)
	s.Page.Set(buyer, Done)
	if s.Sold >= s.Setting.Seats {
		return false
	}
	s.Sold++
	return true
}
```

goint would read the source, visit every state as it does for a spec in Quint, and then [make the same calls in the real code](#testing-real-code). The ideas are those of Quint: a state, steps that choose, and invariants. But this is **another language**. It has no
connection with the files and tools of Quint, and Quint does not say what is right here.

**What a model means is defined in [Lean](../proofs/Goint/Model), and only there.** This document [explains it](#meaning), and if the two do not agree, Lean is right. But if Lean gives another answer than Go, Lean is wrong. It may only [stop with a mistake](#where-go-goes-on) where Go goes on.

Lean begins with a program that is accepted already. So these are only here, and have to be exact: [the grammar](#syntax), [the rules](#rules) with those for [settings](#settings), [observations](#observations), [steps and the end](#steps-and-the-end) and [mutants](#mutants), and [the way from Go to Lean](#from-go-to-lean).

## What it is for

- **Nobody has to learn Quint.** Whoever knows Go can read a model at once. To write one, they learn the few functions of the package `spec`, and what is refused.
- **The test shares the types of the model.** It gets a `*shop.Shop` to compare with, and the arguments and answers are values of Go. With Quint, the test has to declare the variables, the data of each step and the answers a second time, and to decode them.
- **Refusals need no comments.** `RefuseIf` in an action is what the real code must refuse, and what an action returns is its answer. Quint needs `//goint:refuses` and `//goint:answer` for that.

**It is not for finding more mistakes.** A model in Go uses the same core as a spec in Quint, for checking the invariants and for choosing the runs of a test. So both do the same with the same design.

## Principles

- **A model is a Go program.** Go compiles it, `gopls` and `gofmt` work on it, and a test can run it.
- **It means what it means in Go.** goint never gives another answer than Go. It may refuse a model, or [stop with a mistake](#where-go-goes-on) where Go goes on.
- **What is not listed here is refused**, with the place in the source. Nothing is ignored, and nothing is taken for something similar.
- **Every step comes to an end.** A model can still have too many states, as with a number that always grows. Then goint stops at a limit, as for a spec.
- **No result depends on something that Go leaves open or makes random**, such as the order of a map of Go. Only `spec.OneOf` and `spec.Any` choose, and goint takes all ways.

## An example

```go
// Package shop is a shop that must not sell a seat twice.
package shop

import "github.com/ymmt2005/goint/spec"

// Setting is the size of the shop. The design must hold in each of the Settings.
type Setting struct{ Seats int }

var Settings = map[string]Setting{
	"one seat":  {Seats: 1},
	"two seats": {Seats: 2},
}

type Page string

const (
	Choosing Page = "Choosing"
	Paying   Page = "Paying"
	Done     Page = "Done"
)

// Shop is the state.
type Shop struct {
	Setting Setting
	Sold    int
	Page    spec.Map[string, Page]
}

func (s *Shop) Init(setting Setting) {
	s.Setting = setting
	s.Page.Set("ann", Choosing)
	s.Page.Set("bob", Choosing)
}

// Step says what the world tries.
func (s *Shop) Step() {
	buyer := spec.OneOf(s.Page.Keys())
	spec.Any(
		func() { s.Choose(buyer) },
		func() { s.Pay(buyer) },
	)
}

// Choose lets a buyer go on to pay if there is a seat.
func (s *Shop) Choose(buyer string) {
	spec.RefuseIf(s.Page.At(buyer) != Choosing)
	spec.RefuseIf(s.Sold >= s.Setting.Seats)
	s.Page.Set(buyer, Paying)
}

// Here is Pay, as above.

// NeverOversold is an invariant: it is true in every state.
func (s *Shop) NeverOversold() bool { return s.Sold <= s.Setting.Seats }

// SoldOut is an observation: some state must reach it.
func (s *Shop) SoldOut() { spec.MustObserve(s.Sold == s.Setting.Seats) }
```

## Syntax

A model is one package, without its tests. The go command says which files belong to it. `go/parser` and `go/types` read them first, with the rules of Go for names, types, constants and unused variables. So whatever follows is only about programs that Go accepts. This grammar is a part of that of
[the Go specification](https://go.dev/ref/spec), and uses its names and its notation. What it does not define, such as `identifier`, `ConstDecl` and `ExpressionList`, is as there.

### Declarations and types

```ebnf
SourceFile   = PackageClause ";" [ ImportDecl ";" ] { TopLevelDecl ";" } .
                                                        // Only "github.com/ymmt2005/goint/spec" and helper packages, see "Helper packages".
TopLevelDecl = ConstDecl | TypeDecl | SettingsDecl | FunctionDecl | TemporalDecl .
SettingsDecl = "var" "Settings" "=" "map" "[" "string" "]" TypeName LiteralValue .

TypeDecl     = "type" ( TypeSpec | "(" { TypeSpec ";" } ")" ) .
TypeSpec     = identifier ( Type | InterfaceType ) .
Type         = "bool" | "int" | "string" | TypeName | StructType | CollectionType .
StructType   = "struct" "{" { IdentifierList Type ";" } "}" .
CollectionType = "spec.List" "[" Type "]" | "spec.Set" "[" Type "]" | "spec.Map" "[" Type "," Type "]" .
InterfaceType = "interface" "{" identifier "(" ")" ";" "}" .      // See "Interfaces".

FunctionDecl = "func" [ Receiver ] identifier Parameters [ Result ] Block .
Result       = Type | "(" Type { "," Type } [ "," ] ")" .
Receiver     = "(" [ identifier ] [ "*" ] TypeName ")" .
Parameters   = "(" [ ParameterDecl { "," ParameterDecl } [ "," ] ] ")" .
ParameterDecl = [ IdentifierList ] ( Type | FunctionType | "*" TypeName ) .   // "*" is only for a property of a step, see "Steps and the end".
FunctionType = "func" Parameters Result .                         // See "Functions as values".

TemporalDecl = "func" Receiver identifier "(" ")" TemporalBody .  // See "Steps and the end".
TemporalBody = "spec.Temporal" "{" "return" Temporal [ ";" ] "}" .
Temporal     = "spec.EventuallyAlways" "(" Condition [ "," ] ")"
             | "spec.LeadsTo" "(" Condition "," Condition [ "," ] ")"
             | "spec.ForEach" "(" Expression "," "func" "(" identifier Type ")" TemporalBody [ "," ] ")" .
Condition    = FunctionLit | identifier "." identifier .
```

There are no type parameters, no embedded fields, no fields with the name `_`, and no type has itself in it.

### Statements

```ebnf
Block        = "{" { Statement ";" } "}" .
Statement    = VarDecl | ShortVarDecl | Assignment | IncDecStmt | IfStmt | SwitchStmt | TypeSwitchStmt | ForStmt | ReturnStmt | Block
             | Call | Change | Require | RefuseIf | OneOf | Any | MustObserve | Fair .

VarDecl      = "var" IdentifierList ( Type [ "=" ExpressionList ] | "=" ExpressionList ) .
ShortVarDecl = IdentifierList ":=" ( ExpressionList | TypeAssertion ) | identifier ":=" Function .
Assignment   = PlaceList ( "=" ( ExpressionList | TypeAssertion ) | ( "+=" | "-=" | "*=" | "/=" | "%=" ) Expression ) .
TypeAssertion = PrimaryExpr "." "(" TypeName ")" .                // v, ok := x.(T)
IncDecStmt   = Place ( "++" | "--" ) .
PlaceList    = Place { "," Place } .
Place        = identifier { "." identifier } .
Change       = Place "." ( "Set" | "Delete" | "Append" | "Add" | "Remove" ) "(" ExpressionList [ "," ] ")" .

IfStmt       = "if" [ SimpleStmt ";" ] Expression Block [ "else" ( IfStmt | Block ) ] .
SwitchStmt   = "switch" [ SimpleStmt ";" ] [ Expression ] "{" { SwitchCase ":" { Statement ";" } } "}" .
SwitchCase   = "case" ExpressionList | "default" .
TypeSwitchStmt = "switch" [ SimpleStmt ";" ] [ identifier ":=" ] PrimaryExpr "." "(" "type" ")" "{" { TypeCase ":" { Statement ";" } } "}" .
TypeCase     = "case" ( TypeName | "nil" ) { "," ( TypeName | "nil" ) } | "default" .
SimpleStmt   = ShortVarDecl | Assignment | IncDecStmt .
ForStmt      = "for" [ identifier ":=" ] "range" Expression Block                   // The expression is an int,
             | "for" identifier "," identifier ":=" "range" Expression ".All()" Block     // a spec.List: index and element
             | "for" identifier ":=" "range" Expression ".All()" Block .                  // a spec.Set
ReturnStmt   = "return" [ ExpressionList ] .

Require      = "spec.Require" "(" Expression ")" .
RefuseIf     = "spec.RefuseIf" "(" Expression ")" .
MustObserve  = "spec.MustObserve" "(" Expression ")" .
Fair         = ( "spec.StrongFair" | "spec.WeakFair" ) "(" [ ExpressionList [ "," ] ] ")" .
OneOf        = identifier ":=" "spec.OneOf" "(" Expression ")" .
Any          = "spec.Any" "(" [ Way { "," Way } [ "," ] ] ")" .
Way          = "func" "(" ")" Block | identifier "." identifier .     // s.Commit is func() { s.Commit() }
```

### Expressions

```ebnf
Expression   = UnaryExpr | Expression binary_op Expression .
binary_op    = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/" | "%" .
UnaryExpr    = PrimaryExpr | ( "!" | "-" ) UnaryExpr .
PrimaryExpr  = Constant | identifier | "(" Expression ")" | Literal | Call | Library
             | MapOf | PrimaryExpr "." identifier .
Literal      = TypeName LiteralValue .                           // The type is a struct.
MapOf        = "spec.MapOf" "(" "map" "[" Type "]" Type LiteralValue [ "," ] ")" .
Call         = [ PrimaryExpr "." ] identifier "(" [ Argument { "," Argument } [ "," ] ] ")" .
Argument     = Expression | Function .
Function     = FunctionLit | [ PrimaryExpr "." ] identifier .       // The second form is short for a literal.
FunctionLit  = "func" Parameters Result Block .
Library      = ( "min" | "max" ) "(" ExpressionList [ "," ] ")" | "spec." identifier [ "[" Type "]" ] "(" ... ")" | PrimaryExpr "." identifier "(" ... ")" .
```

A `Constant` is any expression for which Go has a constant value of one of the types above. Go works it out. The order `<`, `min`, `max` and arithmetic are only for `int`.

`Change` and `Library` are these, where x and y are values of the type of the elements, k is a key, and v a value:

| Type | `Change`, a statement | `Library`, an expression |
|---|---|---|
| `spec.Map[K, V]` | `m.Set(k, v)`, `m.Delete(k)` | `m.At(k)`, `m.Has(k)`, `m.Keys()`, `spec.MapOf(map[K]V{k: v})` |
| `spec.List[T]` | `l.Append(x, y)`, `l.Set(i, x)` | `l.At(i)`, `l.Len()`, `l.Slice(i, j)`, `l.Concat(l2)`, `spec.ListOf(x, y)` |
| `spec.Set[T]` | `s.Add(x)`, `s.Remove(x)` | `s.Has(x)`, `s.Len()`, `s.Union(t)`, `s.Intersect(t)`, `s.Minus(t)`, `s.SubsetOf(t)`, `spec.SetOf(x, y)`, `spec.Below(n)` |

`spec.Below(n)` has the numbers from 0 to n-1. These ask about each element of a set:

| Go | Value |
|---|---|
| `spec.ForAll(s, f)`, `spec.Exists(s, f)` | Whether f is true for all elements, or for some |
| `spec.Filter(s, f)`, `spec.Apply(s, f)` | The elements for which f is true, or the set of all results |

f is a [`Function`](#functions-as-values) with one parameter. Go must know the type of the elements. So the empty set is `spec.SetOf[T]()`, and a set with several cases of an [interface](#interfaces) is `spec.SetOf[Phase](Waiting{}, Denied{})`.

`spec.MapOf` has a literal of a map of Go in it, such as `spec.MapOf(map[string]Page{"ann": Choosing, "bob": Paying})`. Its keys are constants, so that Go finds a key that is there twice. For other keys, there is `m.Set(k, v)`. Go lets a value leave out its type, as in `{Start: 3}`. Here, this is only for a struct of the model. What a list, a set or a map has inside is not for a model, so an empty one is `spec.SetOf[T]()` also here.

Nothing in the column `Library` is a statement, so `s.Union(t)` alone in a line is refused: its value would be lost. A `Call` is of a function or a method of this package, or of a variable that has a function.

## Rules

A program with this syntax is a model if it also follows these rules. Each of them is there for one of the principles.

**Names and types.** The grammar alone cannot say what a name is, so this rule is about what `go/types` finds:

- Each name stands for one of these: a constant, a type, a field, a function or a method of this package, an imported package, a parameter, a local variable, `_`, `bool`, `int`, `string`, `true`, `false`, `iota`, `min`, `max`, `nil` as the value of an interface, or something of the package `spec` that this document lists. So `len`, `append`, `make` and `panic` are not possible.
- Each variable, and each expression that is not a constant, has one of the types above, except for the receiver of the state, `next` in a [property of a step](#what-is-true-of-each-step), a call with several results, `x.All()` after `range`, and the maps of Go in `Settings` and `spec.MapOf`. A local variable or a parameter can also have [a function](#functions-as-values).
- A type is not a function: there are no conversions, except in constants.
- A constant string is valid UTF-8.

**Several results.** A function can have more than one, as `func (g Group) join(id int) (Group, Response)`.

- A call of a pure one stands alone after `=`, `:=` or `return`, as in `group, answer := g.join(id)`, or `group, _ := g.join(id)` if nobody needs the answer. A call of an action is a statement, as always. Go also takes `f(g.join(id))`, with the results as all arguments of f. goint refuses this, since a reader cannot see there how many arguments f gets.
- Results have no names. With names, `return` alone would return something, and a result would be one more local variable.

**No recursion.** No function calls itself, directly or through others. With loops only over a number, a list or a set, everything comes to an end.

**Pure functions.** A function is *pure* if it neither assigns to the state nor changes it with a `Change`, and does not use `Require`, `RefuseIf`, `OneOf`, `Any`, `MustObserve`, `StrongFair`, `WeakFair` or a call as a statement. Every other function is an **action**.

- An expression can only call pure functions. So it does not matter in which order Go evaluates the parts of an expression, which Go leaves open in some cases.
- An action can be called only as a statement. What it returns is lost there, but [a test sees it](#testing-real-code).
- A `Function` is pure. A literal changes only its own variables, and not those around it, for the same reason.
- Only a pure function can have a function as a parameter. The arguments of the actions that `Step` calls are in a trace, and a function cannot be shown there. One rule for all actions is simpler.
- Each action is `Init`, `Step` or an [observation](#observations), or another function calls it. So goint says if `Step` has forgotten one. This also finds an invariant that changes the state by mistake, which makes it an action.

No function has the name `init`, since Go would call it before everything else.

**Everything is a value.** A copy of a list, a set or a map shares nothing with it, as with a number. After `b := a`, a change of b leaves a as it is. `==` compares the contents. So each type can be that of an element or a key, and a message with a list in it can be in a set. There are no slices and no maps of Go, which are shared, and which Go cannot compare. The
only maps of Go are the literals of [`Settings`](#settings) and in `spec.MapOf`.

**No change is lost.** A change of a copy has no effect if nobody reads the copy afterwards. Go refuses `s.Nodes.At(i).Log.Append(x)`, since there is no place for the change. goint refuses these, too:

```go
n := s.Nodes.At(i) // n is a copy.
n.Log.Append(x)    // Error without s.Nodes.Set(i, n).

for _, e := range n.Log.All() { // e is a copy.
	e.Done = true // Error: nothing reads e.
}
```

After a `Change` of a local variable, and after an assignment to one of its fields, there must be a way on which an expression reads the variable before it gets another value as a whole. A parameter, a receiver that is a value, and the variables of a loop are local variables as well. A [function](#functions-as-values) reads the variables around it where it is called. To read another field is enough, so this does not find every lost change.

**There is one state.** Exactly one type has the methods `Init` and `Step`, and is a struct: the state. They return nothing, and only `Init` can have a parameter, which is the [setting](#settings). The name of this type appears only in its declaration, in receivers, as `*T`, and as the parameter of a [property of a step](#steps-and-the-end). So no variable, field or literal can be a second state. The receiver appears only in `s.Field`, in `s.Method()`, and as `s.Method` in an `Any` or where a function is wanted. No other type has methods with
a pointer receiver.

**Who says no.** `Require` is what the world cannot do, and is only in `Step` and `Init` themselves. `RefuseIf` is what the system refuses, and is only in the actions that `Step` calls, and in functions that only these call. A no that changes the state, or whose reason matters, is an answer of the action instead.

**Invariants.** Each exported pure method of the state without a parameter and with the result `bool` is one. There must be at least one of these or of the [properties of steps and of the end](#steps-and-the-end). Such a method with a small letter is an error if nothing calls it, since it is most likely an invariant that nobody checks.

### Helper packages

Two models can need the same rule, such as what a server takes in. With two copies of it, somebody changes one and forgets the other. So a model can import a package for it:

```go
// Package quorum has what a majority is, for all models of the servers.
package quorum

import "github.com/ymmt2005/goint/spec"

func IsMajority(some, all spec.Set[string]) bool { return 2*some.Len() > all.Len() }
```

- A helper package is in the same module as the model. It has only constants, types and pure functions, with the syntax and the rules of this document, and no type with `Init` or `Step`. It can import other helper packages.
- "This package" in the rules means the model with all helper packages that it imports. So a function of a helper package can also get a function as a parameter.
- [A mutant](#mutants) can be there, too.

The real code can import a helper package as well. But then a test cannot find a mistake in it, since the model has the same one.

### Functions as values

A function can be a local variable or a parameter, as the closures of Go. Here, members share partitions. If some are left over, those with the most may keep one more:

```go
// MayKeep says how many partitions each member may keep.
func (g *Group) MayKeep(partitions int) spec.Map[int, int] {
	members := g.Target.Keys()
	size := func(m int) int { return g.Target.At(m).Len() }
	more := func(a, b int) bool { return size(a) > size(b) || size(a) == size(b) && a < b }

	var keep spec.Map[int, int]
	for m := range members.All() {
		share := partitions / members.Len()
		if count(members, func(o int) bool { return more(o, m) }) < partitions%members.Len() {
			share++
		}
		keep.Set(m, share)
	}
	return keep
}

func count(members spec.Set[int], is func(int) bool) int { return spec.Filter(members, is).Len() }
```

- **It is pure,** as each function that an expression calls. It reads the variables around it when it is called, so it sees what has changed since its declaration.
- **Nothing assigns to it again.** So goint knows which function each call means. With `var f func(int) int` and `f = ...`, a function could also call itself, and never end.
- **It is nowhere else.** The state cannot have one, since goint compares states with `==`, and Go has none for functions. With one in another struct or as a result, goint could not see any more which function a call means.

**Every other form is short for a function literal:**

| Go | The same as |
|---|---|
| `isUp`, a function of the package or of `spec`, or a variable that has a function | `func(m Member) bool { return isUp(m) }` |
| `x.Has`, a method of the package or of `spec` | `func(m Member) bool { return x.Has(m) }`, but x gets its value at once, also if nobody calls the function. Only the state is the same one for both |
| `Member.isUp`, with a type | `func(m Member) bool { return m.isUp() }` |

The rule about [recursion](#rules) looks at the source: what a function literal calls counts for the function in which it is, and a function whose name is a value counts as called there. This is enough, since a type of a function has no name, so a function cannot be its own argument.

### Interfaces

A value that is one of several **cases**, each with its own data, has an interface as its type, and a struct for each case. Here, only an approved or a redeemed code knows a person:

```go
// Phase is the state of a device code. It is nil if the device has not asked for a code yet.
type Phase interface{ isPhase() }

type (
	Waiting  struct{}
	Approved struct{ User Person }
	Denied   struct{}
	Expired  struct{}
	Redeemed struct{ User Person }
)

func (Waiting) isPhase()  {}
func (Approved) isPhase() {}
func (Denied) isPhase()   {}
func (Expired) isPhase()  {}
func (Redeemed) isPhase() {}
```

- The interface has exactly one method, with a small letter, no parameters and no result. This is its **mark**. No other interface has it.
- The cases are the types with this mark. Each of them is a struct, and there is at least one. The body of the mark is empty, its receiver is a value, and nothing calls it. A type has at most one mark.
- An interface has its cases in it. So no case has a field that leads back to the interface.
- A value of a case can be wherever Go allows one of the interface.
- `v, ok := x.(Approved)` is a statement of its own, or stands before the `;` of an `if` or a `switch`. `Approved` must be a case of the interface of x, and not an interface. Without `ok`, goint refuses it: the author has to say what follows for another case.
- A `switch x := x.(type)` has each case of the interface, or a `default`. Go says nothing about one that is missing. `case nil` is possible, but need not be there. Nothing else can stand after `case`, such as an interface.

If no case has data, constants of a type such as `type Page string` are enough.

## Meaning

**A model means what it means in Go.** The definition is in Lean: [Value.lean](../proofs/Goint/Model/Value.lean) has the values and their order, [Syntax.lean](../proofs/Goint/Model/Syntax.lean) the forms of expressions and statements, and [Semantics.lean](../proofs/Goint/Model/Semantics.lean) what they mean. It can run, and [Examples.lean](../proofs/Goint/Model/Examples.lean) has many small programs with their results. This section is no second definition. It only explains what is not in Go, or is easy to get wrong.

### Values that nobody has set

They are those of Go: `false`, 0, `""`, and nil for an interface. A list, a set or a map is empty then, and can be used at once.

`m.At(k)` is such a value if m does not have the key k, as `m[k]` for a map of Go. But a map that has a key with this value is not equal to one without the key. So if some steps put an empty set there, and others leave the key out, goint visits the same situation twice. Nothing is wrong then, but it takes longer. It is best if `Init` sets all keys.

### The order of values

A loop over a set goes through its elements in an order that is always the same: numbers go up, strings are in the order of `<`, false is before true, and structs go by the first field that differs. Lists, sets and maps are elements, too, and so have an order. In an interface, nil is the first value, and then the cases follow by their names.

A loop has the set or the list from before it. So the body can change the variable, and the loop does not notice.

### Choices

`Step` can end in several ways, and goint follows all of them:

- **`x := spec.OneOf(s)`** goes on once with each element of s. Without an element, the way ends here.
- **`spec.Any(f, g)`** goes on after f, and also after g. A `return` in f ends only f.
- **`spec.Require(c)`** ends a way if c is false, and **`spec.RefuseIf(c)`** if c is true. It is as if nobody had begun this step, so what the way has changed before is gone.

An action can choose, too, but then the model is not for [a test](#testing-real-code).

### Mistakes

goint stops with a mistake where Go would panic:

- `/` and `%` with 0 on the right side.
- `l.At(i)` and `l.Set(i, x)` if the list has no element i.
- `l.Slice(i, j)`, which has the elements from i to before j, unless 0 ≤ i ≤ j ≤ `l.Len()`.

These matter, too:

- It is a mistake also if nobody uses the value, and if another way of an `Any` has none.
- `spec.ForAll` and its relatives ask about every element, also if one of them decides already. So a mistake for one element is always found. `&&` and `||` are as in Go.
- What comes after a `Require` that is false, or after a `RefuseIf` that is true, cannot be a mistake.

### Where Go goes on

In these cases, goint stops with a mistake, and Go goes on:

- A number does not fit in an `int`. It has 64 bits, as in Go on all systems for which goint has a release. Go goes on with a wrong number.
- A type switch meets nil, and has neither a `case nil` nor a `default`. Go goes on after the switch.

goint and Go can also run out of memory.

### When a model is right

A state is **reachable** if `Init` leads to it, or `Step` from another reachable state. A model is **right** if there is such a state, each invariant is true in all of them, and nothing is a mistake. This must be so in each of its [settings](#settings).

[What must be true of each step, and in the end](#steps-and-the-end), must be so as well, and `[ok]` names the [promises](#fairness) that it relies on.

`[ok]` also says that some reachable state has each of the [observations](#observations). A state in which no step is possible is no mistake. But goint warns if no step is possible in any state, as it does for a spec, and if an action is refused in every call: the model most likely says less than its author thinks.

## Settings

A design is often in use in more than one place, or must be checked with more than one size. Then the model has a map with a name for each:

```go
// Setting is what can be different where the design is in use. It must hold in each of the Settings.
type Setting struct {
	// Leak: others can read the responses to the client.
	Leak bool
	// Consent: the server asks people before it issues a code.
	Consent bool
}

var Settings = map[string]Setting{
	"private": {},
	"leak":    {Leak: true, Consent: true},
}

func (s *CodeFlow) Init(setting Setting) {
	s.Setting = setting
	...
```

- `Settings` is the only variable outside of functions. It is a literal of a map of Go with at least one entry and constant keys, which are not empty, and its type is a map from `string` to a struct. Nothing in the model reads or changes it. A mistake in a value is a mistake of the model in every setting, since Go works out all of them first.
- If there is one, `Init` has one parameter, of the type of its values. Otherwise, `Init` has none.
- goint checks the model once for each setting, and names it in the result. The model must be right in every one.
- A test says in which setting the real code is in use.

A rule that is the same in every setting does not belong there. Most rules need no name at all, since a [mutant](#mutants) can take them away. A rule in two places needs a constant, which one mutant can change.

## Observations

A design in which nothing works keeps every invariant. So a model can say what some state must reach:

```go
// VictimSignsIn is the ordinary case.
func (s *CodeFlow) VictimSignsIn() {
	spec.MustObserve(s.Tokens.Has(Token{Victim, Code{Victim, Flow1}}))
}
```

An **observation** is an exported method of the state without a parameter and without a result, and `spec.MustObserve(c)` is its only statement. This call is nowhere else, and nothing calls an observation. In each setting, c must be true in some reachable state, and have no mistake in any. c is pure. If only some settings can reach it, c says so, as in `spec.MustObserve(!s.Setting.CanFail || s.Late.Len() > 0)`.

If somebody writes it as an invariant by mistake, it is mostly false in the first state, and goint says so.

## Steps and the end

An invariant is about one state. Other methods are about what happens. Here, two people share a printer, and can wait for a page at the same time. [The whole model](../manual/examples/temporal/model/model.go) is next to [the one in Quint](../manual/examples/temporal/printer.qnt), which [the manual](https://ymmt2005.github.io/goint/temporal.html) explains.

### What is true of each step

```go
// OneByOne: in each step, one person asks or gets a page.
func (p *Printer) OneByOne(next *Printer) bool {
	return next.Waiting.Minus(p.Waiting).Len()+p.Waiting.Minus(next.Waiting).Len() == 1
}
```

A **property of a step** is an exported pure method of the state with the state after the step as its only parameter, and with the result `bool`. It must be true for each step from a reachable state, except for one that changes nothing. Such a method can say that a number never goes down, or that something is there forever.

`next` is there only to read its fields and to call its pure methods. Nothing else has such a parameter.

### What happens in the end

```go
// Served: whoever waits gets the page at some time.
func (p *Printer) Served() spec.Temporal {
	return spec.ForEach(people(), func(person string) spec.Temporal {
		return spec.LeadsTo(
			func() bool { return p.Waiting.Has(person) },
			func() bool { return !p.Waiting.Has(person) },
		)
	})
}
```

A **property of the end** is an exported method of the state without a parameter and with the result `spec.Temporal`. Nothing else has this result:

| Go | Meaning |
|---|---|
| `spec.LeadsTo(f, g)` | Whenever f is true, g is true at that time or later |
| `spec.EventuallyAlways(f)` | From some time on, f is true forever |
| `spec.ForEach(s, func(x T) spec.Temporal { ... })` | The property inside is true for each element of s |

**Go shows what they mean**: the method runs once, in the first state. So s has its value from there. The functions f and g get called later, again and again, and see the state of that time. They are [functions](#functions-as-values) without a parameter, and a mistake in one of them is a mistake of the model in every reachable state.

Each of them is a function literal, or a method of the state such as `p.IsBusy`. It cannot be `p.Server.IsUp`: Go would copy `p.Server` in the first state, and the function would never see another one. So write `func() bool { return p.Server.IsUp() }`.

### Fairness

In the model above, Ann can ask for a page, and then nothing happens any more. To goint, a system that stops is as good as one that goes on. So `Step` says what cannot wait forever:

```go
func (p *Printer) Step() {
	person := spec.OneOf(people())
	spec.Any(
		// Nobody has to ask.
		func() { p.Ask(person) },
		func() {
			spec.WeakFair(person)
			p.Print(person)
		},
	)
}
```

- **`spec.WeakFair(x)`**: if this is possible all the time, it happens at some time.
- **`spec.StrongFair(x)`**: if this is possible again and again, it happens at some time, even if it is impossible in between.

**Each value of x counts by itself.** Without it, it is enough that somebody gets a turn: with `spec.WeakFair()`, the printer could print for Bob again and again, and Ann would wait forever. For `StrongFair`, this is always a weaker promise. For `WeakFair`, it can also be a stronger one. If each person can print only now and then, but somebody always can, `spec.WeakFair(person)` demands nothing, and `spec.WeakFair()` demands a page. So look at this line with care: goint does not always notice a missing argument.

**It can stand under an `if`.** Here, somebody can stay outside forever, but must not stop anywhere else:

```go
if m.Place.At(p) != Outside {
	spec.WeakFair(p)
}
m.Next(p)
```

The step is then possible, for the promise, only in the states in which the condition is true.

- Both are only in `Step`. They are about the way through `Step` on which they stand, as a whole. So at the top of `Step`, `spec.WeakFair()` says that the system goes on as long as something is possible.
- They are not in a loop, since each of them has one list of values on each way.
- Two of them in the source are two promises, also with the same values.
- A step that changes nothing does not count.
- They mean nothing to the invariants and the properties of a step, which are also true for a system that stops. A model with a promise, but without a property of the end, is an error.

**A promise counts for all properties of the end in the model.** If one of them needs more than another, a [setting](#settings) has the additional promise. The property then asks for something only there:

```go
// In Step:
if s.Setting.AlwaysReturns {
	spec.WeakFair(client)
}
s.Return(client)

// Served: whoever asks gets it, if the others always return theirs.
func (s *Store) Served() spec.Temporal {
	return spec.ForEach(clients(), func(c string) spec.Temporal {
		return spec.LeadsTo(
			func() bool { return s.Setting.AlwaysReturns && s.Asks.Has(c) },
			func() bool { return !s.Asks.Has(c) },
		)
	})
}
```

**The real system must keep each promise**, and no test can show that it does. So begin with `WeakFair`, and take `StrongFair` only for what really gets its turn again and again. A [mutant](#mutants) without the line shows that the model needs it, but nothing shows that a weaker one would do. Therefore, `[ok]` names all promises, such as `assumes: WeakFair(person) for Print`.

## Mutants

[Mutants](https://ymmt2005.github.io/goint/mutants.html) are the same comments as in Quint, and need nothing else to learn:

```go
// Pay takes a payment, and says whether the buyer has got a ticket. Without a seat, the buyer gets the money back.
func (s *Shop) Pay(buyer string) bool {
	spec.RefuseIf(s.Page.At(buyer) != Paying)
	s.Page.Set(buyer, Done)

	//goint:mutant a payment does not look for a seat
	//@breaks NeverOversold
	//@- s.Sold >= s.Setting.Seats
	//@+ false
	if s.Sold >= s.Setting.Seats {
		return false
	}
	s.Sold++
	return true
}
```

All other comments mean nothing. The form of the lines, their order, and where the code after `//@-` must be are as in Quint. These rules are for Go:

- **Code is compared as tokens of Go**, with the semicolons that Go adds at the end of a line. The one after the last line of `//@-` or `//@+` does not count. If a mutant takes out whole statements and puts nothing there, the semicolon after them is gone, too.
- **With the mutant, the package must be a model again**, by the syntax and the rules above. But a name, an import or a function may be left without a use, and a change may be lost. Go refuses the first two, and an author should not have to repair this in a comment. A mutant without `s.Nodes.Set(i, n)` is a useful one.
- **A mutant does not change what a function is.** The actions, the invariants, the observations and the properties of steps and of the end are those of the model without it. So an action without its `RefuseIf` does not become an invariant, and a pure function must stay pure.
- **`//@breaks` has names of invariants, and of [properties of steps and of the end](#steps-and-the-end).** With the mutant, each of them must be false in at least one [setting](#settings). Nobody has to say which one. A mistake, such as a division by zero, is not enough: then there is no answer, and the mutant fails.
- **There is no `//@model`.** The package is the model, so it checks all mutants in it. One in a [helper package](#helper-packages) is for each model that imports the package, also through another one, and has all that `//@breaks` names. There must be at least one, so goint has to look at all models of the module. A mutant can also change a constant or an entry of `Settings`.
- **A mutant must not touch the comment of a declaration.** Above anything at the top level of a file, it needs a blank line after it. It can stand above the comment of the declaration:

```go
//goint:mutant one seat too many
//@breaks NeverOversold
//@- >=
//@+ >

// soldOut says whether there is no seat any more.
func (s *Shop) soldOut() bool { return s.Sold >= s.Setting.Seats }
```

Without the blank line, the mutant would be a part of the documentation. `gofmt` then moves the lines with `//@` away from `//goint:mutant`, and changes them to `// @breaks` and so on. So goint refuses a mutant there, and says that a blank line is missing. Within functions, structs and groups, `gofmt` leaves mutants as they are, except in code that is not indented at all. goint refuses the changed form everywhere. In a group or a struct, goint does not ask for the blank line, but it is better there, too: without it, `go doc` shows the mutant.

**No mutant is lost.** What is an error in Quint is one here, too. So is a mutant in a file of the directory that does not belong to the model, such as a test, and a second one with the same name in the package.

**`//goint:refuses` and `//goint:answer` are errors**, and goint says what to write instead: a `RefuseIf` in the action, and a result.

A mutant also counts for [the runs of a test](#testing-real-code). A call **notices** it if the same call in the same state is refused only with or only without the mutant, has another answer, or leads to another state.
In Quint, a check that is gone can only be noticed if it has a `//goint:refuses`. Here, each `RefuseIf` does. No call can notice a mutant in `Init`, in `Step` itself, or in what is only checked, such as an invariant, since the real code has nothing of these. goint lists the mutants that no call notices, except for those that only change a [promise](#fairness).

In Lean, there is nothing new: a model with a mutant is another model.

## Tests of a model

goint visits every state, so nobody has to write down steps to find a mistake. But one certain order of steps is a good example for readers, and says what the model must do there. This is an ordinary test of Go, in a file `_test.go` next to the model. It makes a state, and calls the actions:

```go
// Both choose the last seat before one of them pays.
func TestLastSeat(t *testing.T) {
	var s Shop
	s.Init(Settings["one seat"])
	s.Choose("ann")
	s.Choose("bob")
	if !s.Pay("ann") {
		t.Error("ann has paid first, and has no ticket")
	}
	if s.Pay("bob") {
		t.Error("bob has got a ticket, too")
	}
	if s.Sold != 1 {
		t.Errorf("%d tickets are sold, want 1", s.Sold)
	}
}

func TestTooLate(t *testing.T) {
	var s Shop
	s.Init(Settings["one seat"])
	s.Choose("ann")
	s.Pay("ann")
	modeltest.Refuses(t, &s, func() { s.Choose("bob") })
}
```

`modeltest` is the package of goint for tests. The test is not a part of the model, so everything of Go is possible there. goint looks there only for a [mutant](#mutants), which is an error in a test. `go test` runs it.

- **A call that the model refuses panics**, with `the model refuses this call`. The stack shows the line of the test and the `RefuseIf`.
- **`modeltest.Refuses(t, &s, f)`** is for a call that the model must refuse. The test fails if the model allows it. After a refusal, the state is the one before, as for goint, also if the action has assigned something before its `RefuseIf`.
- **The state is an ordinary struct.** So the test looks at its fields, such as `s.Sold`, and asks an invariant with `if !s.NeverOversold()`. An [observation](#observations) panics if its condition is false in this state, so `s.SoldOut()` alone is enough.
- **A [property of a step](#what-is-true-of-each-step)** needs two states: `before := s`, then a call, and then `before.OneByOne(&s)`. A call that changes nothing does not count, so a test leaves it out if `s == before`. One [of the end](#what-happens-in-the-end) is not for a test, since a test has an end.
- **`spec.OneOf` and `spec.Any` panic.** A test has to say what happens, and a choice at random would make another test each time. So it cannot call `Step`, or an action or an `Init` that chooses. To try several buyers, it has a loop.
- **A `Require` in `Init` that is false** panics, too.

A test can also begin in a state of its own. It needs all that the actions look at, also the setting:

```go
s := Shop{Setting: Settings["one seat"], Sold: 1, Page: spec.MapOf(map[string]Page{"bob": Paying})}
if s.Pay("bob") {
	t.Error("bob has got a ticket, and there was no seat")
}
```

**Such a test can pass although something is wrong**, and the check of the model by goint does not find these either, since they are in the test:

- **A refusal for another reason.** `Refuses` does not know which `RefuseIf` the author had in mind. With a name that is not in `Settings`, Go gives a shop with 0 seats, which refuses everybody.
- **A call that `Step` never makes.** What the world cannot do is a `Require` in `Step`, which the test does not call. So in the [shop with a lock](#code-that-many-goroutines-use), a test can cancel a payment that nobody has begun.

The test also does not notice [where Go goes on](#where-go-goes-on), such as with a number that does not fit in an `int`. But goint does when it checks the model, in all states that `Step` reaches.

## Testing real code

The model and the real code are in one language and one module, so nothing has to translate names, types or values.

**`Step` says what the world tries, and an action says what the system does.** So each has its own word for no:

| | |
|---|---|
| `spec.Require(c)` in `Step`, and c is false | This does not happen. It is a limit of the model or of the world, such as what an attacker cannot know, and the test does not try it |
| `spec.RefuseIf(c)` in an action, and c is true | **The real code must refuse it.** The test tries it, and expects an error and no change |

In Quint, both are conditions of an action, and the comment [`//goint:refuses`](https://ymmt2005.github.io/goint/choosing-histories.html#refusals-and-answers) says which ones the real code must refuse. What an action returns is its answer, for which Quint needs `//goint:answer`.

Either word in the wrong place is an error. But somebody can still write a rule of the system as a `Require` in `Step`. Then no test tries it, and nothing looks wrong. An `if` around a call and a smaller set for `OneOf` do the same as a `Require`. So the test lists the calls that some way of `Step` left out, for the author to look at, as goint does for conditions
without the comment in Quint.

The test needs a type with a method for each action that `Step` calls. It has the same name, the same parameters and the same results, and an error at the end that says that the code refuses the call. One more method compares the real code with a state of the model:

```go
// real has the methods Choose and Pay of the real shop, which have the right form already.
type real struct{ *tickets.Shop }

func (r real) Same(want *shop.Shop) error { ... }

func TestShop(t *testing.T) {
	modeltest.Run(t, "../shop", "one seat", func(t *testing.T) real {
		return real{&tickets.Shop{Seats: shop.Settings["one seat"].Seats}}
	})
}
```

The third argument is the name of the [setting](#settings) in which the real code is in use, or empty if the model has none.

goint finds the runs, with the answer of the model and its state after each call. The test makes the same calls in the real code. After each call, the answer must be that of the model, and `Same` must find no difference. After a call that the model refuses, its state is the one before, also if the action has assigned something before its
`RefuseIf`.

**What a test tries.** goint chooses the runs as [for a spec in Quint](https://ymmt2005.github.io/goint/choosing-histories.html): each pair of facts about the state and the call with each action, a call that notices each [mutant](#mutants), and some steps more after that. A model in Go has the same kinds of values, so nothing new is needed.
The limit for the steps and the random runs for a model that is too large are the same, too.

This is less than every call in every reachable state, which Theorem 3 needs. That is too much for most models, but a test could ask for it if the model is small.

**How the runs run.** They do not depend on each other, so they run in parallel. A test can use a part of the real system again for the next run, such as a server with its connections, if nothing of the last run stays in it.

**What the model must look like for this.** `Init` ends in exactly one way. `Step` has only `OneOf`, `Any`, `Require`, `if`, `switch`, local variables, [promises](#fairness), and calls of actions. Each way through it has at most one call, and nothing after it. The actions are exported, and do not choose. What chance decides is an argument, so that the test can
make it happen.

**What a passing test says**, if it makes every call in every reachable state, is Theorem 3: for every sequence of calls that the world can make, and not only for those of the test, the real code gives the answers of the model, and `Same` finds no difference after them. This needs two assumptions about the real code, and no test can show them:

- States for which `Same` finds no difference to the same state of the model do the same from then on. A counter that `Same` does not compare is an example where this fails.
- What the real code does depends only on its state and the call. So chance, a clock and other goroutines may not change what a test sees. A test that sets the clock itself, as in [examples/login](../examples/login), is fine.

**A test can have the whole run in advance.** Some real code does something by itself when a time is over, such as a server that gives up a client. In the model, this is a step like any other. But the test must set the timer some steps before, so that it runs out in the right one. It gets all steps from `Runs`, and lets `Replay` make the calls. `Run` is both, for a test that does not need this:

```go
modeltest.Runs(t, ".", "one topic", func(t *testing.T, steps []modeltest.Step[*Kafka]) {
	synctest.Test(t, func(t *testing.T) {
		modeltest.Replay(t, steps, newCluster(t, steps))
	})
})
```

Each `modeltest.Step` has the name of the action, its arguments, whether the model refuses the call, its answers, and the state after it. The first one has only the state after `Init`. In a bubble of `testing/synctest`, as here, no time is lost with waiting.

This shows less than Theorem 3. The test sets the timers so that they fit the steps that follow, and `Same` cannot see a timer, so the first assumption does not hold. **The real code is right if its timers run out as in these runs.** Nothing is known about other times.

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
			spec.Require(s.Orders.At(buyer) == Paying)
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
	spec.RefuseIf(s.Orders.At(buyer) != None)
	spec.RefuseIf(s.Orders.Keys().Len() >= s.Setting.Seats)
	s.Orders.Set(buyer, Paying)
}

// Pay is the answer of the payment service.
func (s *Shop) Pay(buyer string, ok bool) Answer {
	if !ok {
		s.Orders.Delete(buyer)
		return Declined
	}
	s.Orders.Set(buyer, Sold)
	return Ticket
}

// Cancel is a buyer who goes away while paying.
func (s *Shop) Cancel(buyer string) Answer {
	s.Orders.Delete(buyer)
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
- **All reasons for a refusal.** In Quint, a step has the reasons of each condition that forbids it, whatever their order. Here, the action ends at the first `RefuseIf` that is true, as Go would. If the real code looks at the conditions in another order, it gives another reason, and is still right.
  So a test can only see that the code refuses, and every error counts as that, also one from a broken connection. If the reason matters, let the action return it, and have no `RefuseIf` for it.
  The test must also stop by itself if something else breaks, such as the connection. Otherwise, this looks like a refusal.

## What is proved, and what is not

| | In Lean | File |
|---|---|---|
| Values: lists, sets and maps, and their order. `==` compares the contents: two sets with the same elements are the same value, and so are two maps with the same entries | `Value`, `set_ext`, `map_ext` | [Value.lean](../proofs/Goint/Model/Value.lean) |
| This needs the normal form of a value, and every operator keeps it | `Prim.normal`, `Each.normal` | [Semantics.lean](../proofs/Goint/Model/Semantics.lean) |
| Abstract syntax, and which functions are pure | `Stmt`, `Stmt.pure`, `Stmt.ok` | [Syntax.lean](../proofs/Goint/Model/Syntax.lean) |
| The meaning | `Expr.eval`, `Stmt.run`, `Model.Right`, `Model.Ok`, and `Temporal.holds` with `Model.Fair` for [the end](#steps-and-the-end) | [Semantics.lean](../proofs/Goint/Model/Semantics.lean) |
| **Theorem 1.** A pure body ends in exactly one way, and does not change the state | `pure_run` | [Search.lean](../proofs/Goint/Model/Search.lean) |
| **Theorem 2.** If `Init` leads to a state, and a set of states has all that `Init` and `Step` lead to, and nothing is wrong in them or in the steps from them, the model is right. If each of them is reachable, they have all observations, and the properties of the end are true, goint may say `[ok]` | `right_of_closed`, `ok_of_closed` | [Search.lean](../proofs/Goint/Model/Search.lean) |
| **Theorem 3.** What a passing test says | `tested` | [Test.lean](../proofs/Goint/Model/Test.lean) |
| The shop above is right in both settings, and facts about Go and the package `spec` in which a mistake is likely | `one_seat_ok`, `two_seats_ok` | [Examples.lean](../proofs/Goint/Model/Examples.lean) |
| The printer above serves everybody, and does not without its `WeakFair` | `printer_ok`, `printer_can_stop` | [Examples.lean](../proofs/Goint/Model/Examples.lean) |
| Ann can pay only while a door is open, and it opens and closes. With `StrongFair`, she pays at some time, and with `WeakFair`, she may not | `door_strong`, `door_weak` | [Examples.lean](../proofs/Goint/Model/Examples.lean) |

That everything comes to an end needs no theorem, since Lean refuses a function if it cannot see this.

**These are open:**

- **The way from Go to Lean.** All mistakes that a review found in the first version of this document were here, and none in the meaning of the trees. So tests have to begin with the source of a model, and not with a tree.
- **That the package `spec` does what the definition says.** It has to show values to Go, also to `==`. So it has to keep each list, set and map only once. Only tests can show that it does.
- **The rules and the grammar are not in Lean**, except for the pure functions, and there without the rule that a function literal does not change the variables around it.
- **That Go does what the definition says.** The Go specification is prose, so only tests can show this. [One](../proofs/gofacts_test.go) asks Go for the facts about Go in Examples.lean, and not for those about the package `spec`.
- **How goint finds out what is true in the end.** [Its search](temporal.md) is proved for a graph with conditions, and goint would make one from a model. That this graph says the same as `Model.Fair` and `Temporal.holds` is not proved.
- **That the promises can always be kept.** From each reachable state, some fair run should go on, since a promise is a part of `Step`. There is no theorem for this yet.
- **That what happens under a lock is one step.** Theorem 3 takes this for granted, and the race detector can only find some cases in which it is false.
- **Theorem 3 is about machines in general.** That a model with the form above is one, and that the runs have all calls, is not proved.

### From Go to Lean

Lean begins with the abstract syntax, after `go/types`. What is not in this table has a form of its own in [Syntax.lean](../proofs/Goint/Model/Syntax.lean):

| Go | In Lean |
|---|---|
| A constant expression | `lit` with its value |
| A name | One variable for each declaration, so there are no scopes. `_` is one that nothing reads. Each copy of a body has variables of its own, since two calls of a function can be active at once |
| A call | `call`, with the body of the function in it. The receiver of the state is `self` everywhere, and any other receiver is an argument |
| `isUp`, `x.Has` or `Member.isUp` as a value | The literal for which it [is short](#functions-as-values). For `x.Has`, x is assigned to a new variable before this, unless x is the state. If `x.Has` is an argument, a `call` around that call has x as an argument, and also each local variable that the inner call reads |
| `T{F: e}` | `struct` with all fields, in the order of the declaration. A field that is left out has `Ty.zero` of its type |
| `m.At(k)` | `atKey`, with `Ty.zero` of the type of the values as its last argument |
| `return e, f` for several results | `give` of a struct with the fields `1`, `2` and so on. No field of Go can have such a name |
| `return g(e)` for several results | As `a, b := g(e); return a, b`. If g returns a case and the function its interface, `wrap` is around a or b |
| `p, q = f(e)` | An assignment of the call to a new variable, and then one of its fields to p and q |
| `spec.MapOf(map[K]V{k: v})` | `put` for each entry, beginning with the empty map |
| A call of a function that is a value | `call` with the body of the literal. The variables around it that it reads are further arguments, also of the functions through which it came there |
| `spec.Filter(s, f)` and its relatives | `each`, with the body of f |
| `switch v { case c, d: a; ... default: z }` | An assignment of v to a new variable, also if there is no case. Then `ite` with `v == c \|\| v == d` for each case from the top, and z as the last `else`, wherever it stands. Without v, the conditions are c and d |
| `x op= e`, `x++`, `x--` | `x = x op e`, `x = x op 1` |
| `a > b`, `a >= b`, `a != b` | `lt` and `le` with b before a, and `not` of `eq` |
| `var x T` | An assignment of `Ty.zero` |
| `p, q = e, f` | One `assign`, so e and f get their values before the first write, and the writes follow from left to right |
| `m.Set(k, v)` and every other `Change` | An assignment to the same place, of the map, list or set with the change |
| `if s; c { a } else { b }`, `switch s; v { ... }` | s first, and then the rest |
| A value of a case T where the interface is wanted | `wrap T`, since Go does this without a word |
| `v, ok := x.(T)` | An assignment of `unwrap T` and `is T` |
| `switch v := x.(type) { ... }` | An assignment of x to a new variable, and then `ite` for each clause. Its condition is `is T` for a case T, and `eq` with nil for `nil`. With several cases, it joins them with `\|\|`. A clause begins with an assignment to v: of `unwrap T` if it has a single case T, and of x in every other clause, also for `nil` and `default`. The clause of `default` is the last `else`, wherever it stands. Without one, the last `else` is `mistake` |
| `for i, x := range l.All()` | An assignment of l to a new variable, and then `range` over its length, where the body begins with the assignment of the element to x. For a set, l is the list of its elements, from `all` |
| `for range n` | `range` with a variable that nothing reads |
| `min(a, b, c)`, `min(a)` | `min` of a and `min(b, c)`, and a itself. `max` is the same |
| `spec.Any(f, g)` | `any f (any g never)` |
| `spec.RefuseIf(c)` | `require` with the negation of c |
| `Init(setting)` | One model for each setting, with the value of it in `Init` |
| An invariant | A `call` of it in `invariants` |
| An observation | What its `spec.MustObserve` has, in `observations` |
| A property of a step | A `call` of it in `steps`, with the variable `next` as its argument. In a method that it calls for `next`, the receiver is an argument, too, and not `self` |
| `spec.StrongFair(e, f)`, `spec.WeakFair(e, f)` | An assignment of a struct with the fields `1`, `2` and so on to a new variable. `fair` has this variable, and whether it is the strong one. Each of them in the source has a variable of its own. In Lean, such a promise is called a mark |
| A property of the end | What it returns, in `temporal`. Each condition is a `call` of its function, with the variables around it that it reads as arguments |

### How goint would be tested

The reference is the definition in Lean, which can run, and not a second evaluator in Go. The sources of random models, right by construction, would go three ways, and all states and steps must be the same: through Lean, through goint, and through Go, which compiles the model and takes all ways of its choices.

## Why not let Go run the model?

Go could be the meaning, and not only agree with it: `OneOf` and `Any` can try all ways by running the compiled `Step` again and again. goint would read the source only for the rules. Then no translation could be wrong, and goint would have no copy of the rules of Go. This is the strongest alternative. What speaks for reading the
source:

- **The calls and their arguments** are needed for a trace and for the test of real code, and also which `RefuseIf` was true. Compiled Go has no good way to ask for them.
- **Mistakes that Go hides**, such as a number that does not fit.
- **Speed.** Two-phase commit with 50,816 states took 3.6 s on one core as compiled Go, with states encoded by hand, and 0.1 s in the prototype on 16 cores. The program can also stay one file that needs no Go.

But running the compiled model is the only way to find out whether goint agrees with Go. So this should exist first, as the oracle for the tests, and it is fast enough for small models.

## Decisions

| Question | In this draft | Why, and what else is possible |
|---|---|---|
| The name | GointML | MiGo is [a language for the verification of Go programs](https://arxiv.org/abs/1610.08843) already, and MiG is the name of too many things |
| A number that does not fit in an `int` | A mistake | A model that needs it is most likely wrong. To do as Go would be the simpler rule, but hides the mistake |
| A mistake in one way of an `Any`, although another is possible | A mistake of the model | goint does so for Quint, too |
| A loop over a set | In the [order of values](#the-order-of-values) | Without an order, goint would have to see that it does not matter. This is hard to explain. The order has to be simple, since a model can see it |
| What an invariant is | Each exported pure method `func (s *S) Name() bool` | Nobody has to list them. One with a small letter that nothing calls is an error. A type `spec.Invariant` in place of `bool` would say it, but needs conversions |
| Lists, sets and maps | Values, with methods that change them in their place | Maps and slices of Go are shared, and have no `==`, so a set could not have a message with a list. With maps of Go only in the state, there would be two kinds of maps to learn |
| One of several cases | [An interface with a struct for each](#interfaces) | This is how Go programs do it, such as `go/ast`. One struct with a field for the kind, and the fields of all cases, needs nothing new, and Raft has it. But then a case can have data that does not belong to it |
| nil | The value of an interface that is not set | A key that is not in a map must have some value. To refuse nil would need a case for this in each interface |
| A function | [A local variable or a parameter](#functions-as-values) | Go has it, and a rule against it would only surprise. Functions in the state are not possible, since states need `==` |
| A change that is lost | An error, unless something reads the variable afterwards | This mistake is easy to make. To look at each field would find more, but would be hard to explain |
| Choices inside an action | Allowed in a model, but not for a test | A test could follow what the real code did instead |
| Which runs a test makes | Those that goint chooses for Quint | It is the same core. Every call in every state would be enough for Theorem 3, but is too much for most models |
| Sizes, and other assumptions | [A map of settings](#settings) | A comment for each variant would be one more thing to learn. A map is ordinary Go |
| A refusal | `spec.RefuseIf(c)`, and `spec.Require(c)` only for the world | With one word for both, readers asked who requires it |
| An observation | [A method with `spec.MustObserve(c)`](#observations) | A comment, or a prefix for the name. With a prefix, an invariant could be taken for an observation by mistake, and goint would say `[ok]` |
| One certain order of steps | [An ordinary test of Go](#tests-of-a-model) | goint could have functions for it, as Quint has. But calls, `if` and `t.Error` say the same, and everybody knows them |
| What is true of each step | [A method that gets the next state](#what-is-true-of-each-step) | In Quint, this needs `always`, `next` and `orKeep`. Here, it is an invariant about two states, and nothing new to learn |
| Fairness | [`spec.StrongFair` and `spec.WeakFair` in `Step`](#fairness) | There, a promise is always about something that `Step` can do, so it can be kept. In a formula, as in Quint, one can promise an action that `step` does not have. Then it can be that no run is fair, and every property is true. A formula would also have to repeat the choices and conditions of `Step`. But a property does not show what it relies on, so `[ok]` has to. TLA+ also has the fairness next to the steps in most specs |
| What can be said about the end | [`LeadsTo`, `EventuallyAlways` and `ForEach`](#what-happens-in-the-end) | All that our designs need. Operators that can be put together in any way, as in Quint, would say more, but formulas with several of them are hard to read |
| A rule that two models share | [A helper package](#helper-packages), without a state | A model inside another one would need an answer to whose invariants count, and who refuses |
| Mutants | [The comments of Quint](#mutants), with a blank line above a declaration | One form for both languages. A form with `//goint:` in each line would not need the blank line, but would be a second one to learn, and would put mutants into the documentation |

## What Quint can do and GointML cannot yet

The aim is that a model in Go can say everything that a spec in Quint can, as far as goint supports it. For `fold`, `foldl`, `foldr`, `chooseSome` and `getOnlyElement`, it has loops. For `run`, `then`, `expect` and `fail`, there are [tests of Go](#tests-of-a-model). This is what is missing, with a first idea for each. **None of these is decided.**

| In Quint | Idea for Go | What is hard |
|---|---|---|
| Tuples | Structs | Nothing |
| Polymorphic operators | Type parameters, such as `[T comparable]` | Little. In [the model of Kafka](#kafkas-consumer-groups), one would save a second function |
| Modules with constants | [A map of settings](#settings) does this already | |
| Modules with shared definitions | [Helper packages](#helper-packages) do this already | |
| A module that uses the state and the actions of another one | Not planned without a real design that needs it | What it means: whether the invariants of the inner model hold for the outer one, too, and who refuses if the inner one does |
| `temporal`: formulas that put `always`, `eventually`, `leadsTo`, `enabled` and fairness together in any way | [Properties of steps and of the end](#steps-and-the-end) have the forms that our designs use. `always(eventually(p))` is `LeadsTo` with a function that is always true | Which other form a real design needs |
| `assume` | A condition on the settings | Nothing |
| `nondet` or `step` in a `run`, which goint repeats with other choices | Not planned. goint visits every state, and [a test](#tests-of-a-model) can have a loop over the choices | |
| Numbers without a limit, `^` | Not planned. An `int` that does not fit is a mistake | |
| `Int` and `Nat` as sets, for `goint run` | Not planned. `goint verify` cannot use them either | |

Each row needs its meaning in Lean, and a port of a real design that uses it.

### All subsets, maps and lists

There are no functions for `powerset`, `setOfMaps` and `allListsUpTo`, since loops can do the same, and none of our models needs them:

```go
// subsets has all subsets, from the empty one to servers itself.
func subsets(servers spec.Set[Server]) spec.Set[spec.Set[Server]] {
	all := spec.SetOf(spec.SetOf[Server]())
	for server := range servers.All() {
		for some := range all.All() {
			some.Add(server)
			all.Add(some)
		}
	}
	return all
}
```

An invariant can ask about each of them, and `cut := spec.OneOf(subsets(s.Servers))` chooses any servers, which a network cuts off at once. A loop can also choose for each server whether it is in the set, for each key which value it has, or a list one element after the other. But `Step` cannot have such a loop if the model is for [a test](#testing-real-code).

Mostly there is a simpler model. If messages arrive one by one, one server in each step is enough. And whether a set is a majority needs only its size.

## Left out

These could come as well, for the sake of Go and not of Quint: `break` and `continue`, arrays, conversions, and `+` and `<` for strings.

**There is only one type of numbers**, `int`, and no others are planned. They would save a test some conversions, but prove nothing more. A model with numbers that wrap around needs a small limit anyway, such as `(n + 1) % 8`, or else it has too many states.

These are not planned either: goroutines, channels, `select`, `defer`, `panic` and `recover`, pointers, other imports. **A model is not the real code.** What makes real code hard to check, such as locks and the network, does not belong in it.

## What a prototype has shown

The packages [`spec`](../spec/spec.go) and [`modeltest`](../modeltest/modeltest.go) are throwaways, with which the ports below run as ordinary tests of Go. They refuse nothing, ignore the mutants, and do not choose the runs as goint does. In a small model they make every call in every state, and random runs in a larger one.

Another prototype, which is not in this repository, translates such models to [the core of goint](design.md#architecture), so the search, the traces and the choice of runs stay as they are. The numbers are from single runs.

**The states are right.** Two-phase commit with 6 managers has 50,816 states and 258,702 steps, and compiled Go finds the same ones. With 8 managers, the search takes 2.1 s, and 1.4 s for the spec in Quint.

**Rules that nobody had written down were wrong.** The prototype still had the maps of Go. It said nothing about a write to a nil map and about a division by zero whose result nobody uses, and it wrote `i, m[i] = 1, 5` to the wrong key. This showed only while writing this document. A review then found three more in the document itself: a key that is twice in a
literal, a `switch` without a case, and a second value of the type of the state.

**The connection with simple code is short.** For the shop in [the manual](../manual/examples/tickets), the test of the real code has 23 lines, without comments and empty lines, and the shop did not change. Of these, none declares a type of the model or decodes a value. A model has about as many lines as a spec. This test is not in the repository.

**[Tests of a model](#tests-of-a-model) need only one function**, `modeltest.Refuses`. [The model of this shop](../manual/examples/tickets/model/model.go) has [the two tests](../manual/examples/tickets/model/model_test.go) of its spec in Quint. None of our other specs has any.

**Mutants as comments work.** We put mutants into the shop above and gave each changed file to compiled Go: in a condition, over several lines, for a whole `if`, above an invariant, and in an expression that goes over two lines. Each broke the invariants that it named. `go vet` says nothing about the comments, and `go doc` does not show them if a blank line follows.

### A shop with a lock

We also built the shop that [many goroutines use](#code-that-many-goroutines-use). Its model has 19 states, and the test made every call in every state, which are 102. We planted bugs in the shop. The other test has 16 goroutines that buy at once, with the race detector, and we tried it only for some of them:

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

### The code flow of OAuth

We ported [`code_flow.qnt`](../examples/oauth/code_flow.qnt), a design with an attacker, and [its test](../examples/oauth/codeflow), and ran it as compiled Go. [The model](../examples/oauth/codeflow/model/model.go) and [its test](../examples/oauth/codeflow/model_test.go) are next to those for Quint.

- **It means the same.** The design and its seven variants in Quint have the same numbers of states in Go. The test passes with the real server and client, and it finds the same planted bugs.
- **The first version asked the reader for too much.** It had `Require` for two different things, a switch for a rule that the design always needs, and comments for the variants and the observations. `RefuseIf`, [settings](#settings) and `MustObserve` came from the questions of its first reader. Mutants are the only comments for goint that are left.
- **The test has no types of its own for the model any more**, and no code that chooses a function for each step.
- **All refusals came out right** without a comment.

### Raft

We also ported [the design of etcd's Raft](../oss/etcd/raft.qnt), which has lists, and a set of messages with lists in them, and [the test](../oss/etcd/raft_test.go) of the real library. [The model](../oss/etcd/model/model.go) and [its test](../oss/etcd/model/raft_test.go) are next to those for Quint, too.

- **It means the same.** In all settings that we compared, there are as many states as in Quint, up to 307,769. They have two or three servers, and logs with up to three entries. The larger settings in `oss/etcd` are too large for the throwaway. In the 41,997 steps that goint chooses for the smallest one, each state is the same as in Quint, too.
- **The test sees the same.** With these steps, it finds exactly the same mistakes in the library as the test for Quint: 90 of the 140 in `oss/etcd/mistakes` that the model can show.
- **The test has no types of its own for the model any more.** It puts the messages of the library into a `spec.Set[model.Message]`, and compares a whole server with `==`. It has 239 lines, and the one for Quint has 308.
- **Numbers need conversions.** The library has `uint64`, and the model can only have `int`.
- **The first version of the model had its own functions for the larger and the smaller of two numbers.** So `min` and `max` are now a part of the language.
- **A server is a plain value.** An action takes it out of the map, changes it, and puts it back.
- **It is longer.** The model has 274 lines without comments and empty lines, and the spec in Quint has 145.

### The device flow of OAuth

We ported [`device.qnt`](../examples/oauth/device.qnt) for its phases, which are [the example above](#interfaces). [The model](../examples/oauth/device/model.go) has 483 states, as in Quint, and each of its mutants breaks what it names. In the actions, `v, ok := x.(T)` was enough, and the only type switch is in a function that asks a question.

**A condition needs parentheses** around a struct without data: `if phase == (Waiting{}) {`. Without them, Go takes the `{` for the beginning of the block. The error is `unexpected { at end of statement`, which does not name the reason. `RefuseIf(phase != Waiting{})` needs none.

### Kafka's consumer groups

We ported [the spec of Kafka's consumer groups](../oss/kafka/consumergroup.qnt), which has many rules, and [its test](../oss/kafka/consumergroup_test.go) of a real coordinator. [The model](../oss/kafka/model/model.go) and [its test](../oss/kafka/model/kfake_test.go) use most of the language: functions as values, several results, cases with data, nil, and answers.

- **It means the same.** In the settings that we can visit as a whole, there are as many states as in Quint, up to 801,842, if Quint does not count the last answer and the status of the group. In the 30,898 steps that goint chooses for two of them, each state, answer and status is the same as in Quint.
- **The test sees the same.** With these steps, it finds exactly the same mistakes in the coordinator as the test for Quint: 40 of the 40 in `oss/kafka/mistakes` with two topics, and 32 with three members.
- **The last answer and the status are not in the state any more.** An answer is the result of an action, and the status is a method, which the test calls.
- **The test has no types of its own for the model any more.** It has 354 lines, and the one for Quint has 499.
- **The model is twice as long**: 460 lines without comments and empty lines, and the spec has 221.
- **[Functions as values](#functions-as-values) were enough.** One function that compares all pairs of members serves several invariants.

Some of GointML is there because this port needed it:

- **[A test can have the whole run in advance](#testing-real-code).** The time of a member runs out in the step in which the model says so, but its timer starts some steps before.
- **A function can have [several results](#rules).** A request leads to a group and an answer. The first version of the model had a struct for both, as the spec does.
- **`spec.MapOf`** writes down a map. Before, the settings had a list in its place, and the topic 1 was its element 0.

These were in the way, too. **None of them is decided:**

- **A limit for what an action leads to** must be in `Step` before the call. Here, the rules are pure functions, so `Step` works out the group first and looks at its epoch, and then the action does it again.
- **A field of a request has topics or partitions.** A type parameter would say this better than the two functions that the model has for it.

### TiKV's transactions

We ported [the spec of TiKV's transactions](../oss/tidb/tikv.qnt), the largest one that we have, and [its test](../oss/tidb/tikv_test.go) of a real storage engine. [The model](../oss/tidb/model/model.go) and [its test](../oss/tidb/model/tikv_test.go) are next to those for Quint. Nothing was missing in the language.

- **It means the same.** In the settings that we can visit as a whole, there are as many states as in Quint, up to 396,296, if Quint does not count the last answer. In the 123,603 steps that goint makes for the four settings, each state and answer is the same as in Quint.
- **The test sees the same.** With the steps of the two largest settings, it finds exactly the same mistakes in the engine as the test for Quint: 105 and 109 of the 112 in `oss/tidb/mistakes` that the model can show.
- **The invariants found a mistake in the port.** A function wrote the record of a transaction and always took the lock away, also that of another transaction. Two invariants were false.
- **The requests are an [interface](#interfaces) with six cases.** The spec has one record for all of them, with fields that most requests do not use. In `Step`, a type switch says which action a request leads to, so no action has to look at its kind.
- **`fold` is a loop**, such as the one for the highest time, and the one that looks for deadlocks.
- **Nothing is a `RefuseIf`.** The engine says no in many ways. Each has a reason that the client needs, and some also change what the engine remembers. So [each is an answer](#rules).
- **The details of an error are only in the state after the step**, such as which lock it was. The method for an action does not get this state. So the test looks it up in the whole run, which [`Runs`](#testing-real-code) gives in advance. `Same` could compare the details, too, if the method keeps the error for it.
- **Two calls are left out**, since the answers of the engine look like mistakes. Each is a `Require` in `Step`, and asks the same questions again as the action. This is as with the limit for Kafka.
- **It is longer.** The model has 505 lines without comments and empty lines, and the spec has 297. The test has 341, and the one for Quint has 400.

### MongoDB's storage

We also ported [the model of MongoDB's storage](../oss/mongodb), and its test of a small storage that we wrote. They are not here, since the original has no license.

- **It means the same.** There are as many states as in Quint in three settings, up to 1,137,646, if Quint does not count the last answers. In the 8,064 steps that goint chooses, each state and answer is the same, too.
- **The test sees the same.** We tried the 40 unseen mistakes of that page and 90 of the others. With these steps, it finds 119 of the 130, and these are exactly those that the test for Quint finds.
- **An answer does not have to be guessed.** In Quint, the action for a read has the value as a parameter: `step` tries every value, and a condition takes the right one. In Go, the action returns it.
- **A question about the elements of a list is a loop**, since only a set has `spec.Exists`. A small function with a `return` in the loop was good to read.

### Signing in

[The example for the tests of Go code](../examples/login) has two tests: of the server, and of the function that decides, with a table of all cases. There is [a model](../examples/login/model/model.go) and [the same two tests](../examples/login/model_test.go) for it.

- **A table of cases needs nothing from goint.** The test has a loop over the cases, and calls the function of the model. In Quint, a module of its own writes them down.
- **It means the same.** There are 22 states, as in Quint, and both mutants break what they name. Each of the 12 mistakes that we planted in the server fails the tests for Quint and the tests for Go. Another one fails only those for Quint: a server that counts the wrong entries of all codes together. `Same` cannot see such a counter, and the runs of the throwaway are not those of goint.

### Steps and the end in a real design

[The printer](../manual/examples/temporal/model/model.go) is a small example. We also ported a large spec of a real project, which is not public: several people change the same text, servers store it, and connections, servers and answers of the store can fail. It has a property of a step, and one of the end, which needs fairness for most of its actions.

- **It means the same.** In all settings that we compared, there are as many states as in Quint, and every property holds. Two settings are too large for the throwaway. Each mutant that we ported breaks what it names, also those that only a property of a step or of the end can notice.
- **The fairness means the same, too.** For each fair action, we took the line away, made it weak, or left out its arguments, in Quint and in Go. Both gave the same answer each time. Some of the actions need `StrongFair`, since a server that stops again and again interrupts them.
- **Nobody notices a promise that is stronger than needed.** The spec has strong fairness for all of these actions, and weak fairness is enough for most of them. It would be good if goint could say so.
- **The rules of this design are a [helper package](#helper-packages),** since in Quint, a table of cases has them as well. The table is not ported, and no other model imports the package yet. So how goint finds the models for a mutant there has not been tried.
- **Methods are good for such rules.** In Quint, `take(draft, who, batch)` is a function with the draft as its first argument. Here, it is `draft.Take(who, batch)`, and the package says with the name of the type what it is about.

### What no port needed

Every design with steps in this repository that has a test of real code is a model in Go now, and no port needed what [Quint can do and GointML cannot yet](#what-quint-can-do-and-gointml-cannot-yet).
