import Goint.Model.Value

/-!
# Syntax of GointML

The section "From Go to Lean" of docs/gointml.md has a table from Go to these trees. It is what is left of a model after `go/types` has found no mistake, with these changes:

- Each name stands for one variable, so there are no scopes. Each copy of a body has variables of its own.
- A call has the body of its function in it, also if a variable has the function. No function calls itself, so this comes to an end.
- What can be written with something else is not here, such as `switch`, `x++` and `x.Append(1)`, which is an assignment to x here.
-/

namespace Goint.Model

/-- The operators of Go, and the functions and methods of package spec that need only the values of their arguments. A method that changes a value is here as the function that returns the new one. -/
inductive Prim where
  | not | neg | add | sub | mul | quo | rem | eq | lt | le
  | min | max
  /-- `Len()` of a list or a set. -/
  | len
  /-- `spec.ListOf`, and `At(i)`, `Slice(i, j)`, `Concat(l)`, `Append(x)` and `Set(i, x)` of a list. -/
  | listOf | elemAt | slice | concat | append | setAt
  /-- `spec.SetOf`, `spec.Below`, `All()` as a list, and `Has(x)`, `Union(t)`, `Intersect(t)`, `Minus(t)`, `SubsetOf(t)`, `Add(x)` and `Remove(x)` of a set. -/
  | setOf | below | all | has | union | intersect | minus | subsetOf | add1 | remove
  /-- `Keys()`, `Has(k)`, `At(k)`, `Set(k, v)` and `Delete(k)` of a map. The last argument of `atKey` is the zero value of the type of the values, for a key that is not there. -/
  | keys | hasKey | atKey | put | delete
  /-- A value of the case t as a value of its interface. Go does this without a word. -/
  | wrap (t : String)
  /-- Whether an interface has the case t, and its value. The last argument of `unwrap` is the value that is not set, for another case. Both together are `v, ok := x.(t)`. -/
  | is (t : String) | unwrap (t : String)
deriving Repr, DecidableEq

/-- The functions of package spec that take a function and ask it about each element of a set. -/
inductive Each where
  | forAll | exists | filter
  /-- `spec.Apply`. -/
  | image
deriving Repr, DecidableEq

/-- What can be on the left side of an assignment. -/
inductive Place where
  | self
  | var (x : String)
  | field (p : Place) (f : String)

mutual
/-- An expression has a value, and never changes anything. -/
inductive Expr where
  | lit (v : Value)
  /-- The state, by the receiver of a method. It is only there as the start of a field. -/
  | self
  | var (x : String)
  /-- A literal of a struct has all fields, in the order of the declaration. -/
  | struct (fields : Args)
  | field (e : Expr) (f : String)
  | prim (op : Prim) (args : Args)
  | and (a b : Expr)
  | or (a b : Expr)
  /-- The body is that of a function with the parameter x. -/
  | each (op : Each) (x : String) (set : Expr) (body : Stmt)
  /-- A call of a function with a result. The names are its parameters, its receiver, and all other variables that its body reads: those around a function literal, and those that a call in it needs. -/
  | call (args : Args) (body : Stmt)
/-- Expressions with names, for which some uses have none. -/
inductive Args where
  | nil
  | cons (name : String) (e : Expr) (rest : Args)
inductive Assigns where
  | nil
  | cons (p : Place) (e : Expr) (rest : Assigns)
inductive Stmt where
  | skip
  /-- A type switch without a default is this for nil, if it has no case for that. -/
  | mistake
  | seq (a b : Stmt)
  /-- `p1, p2 = e1, e2`, and also `:=` and `var`. -/
  | assign (as : Assigns)
  | ite (cond : Expr) (yes no : Stmt)
  /-- `for x := range n`. n gets its value once, and there is no round if it is negative. What the body assigns to x ends with the round. -/
  | range (x : String) (n : Expr) (body : Stmt)
  | ret
  | give (e : Expr)
  /-- A call as a statement. What it returns is lost, but a test can see it. -/
  | call (name : String) (args : Args) (body : Stmt)
  | require (cond : Expr)
  /-- `x := spec.OneOf(set)`. -/
  | oneOf (x : String) (set : Expr)
  /-- `spec.Any` without any function. -/
  | never
  /-- `spec.Any(func() { way }, rest...)`. -/
  | any (way rest : Stmt)
end

/-! ## Pure functions -/

/-- A place in a local variable, and not in the state. -/
def Place.local : Place → Bool
  | self => false
  | var _ => true
  | field p _ => p.local

def Assigns.local : Assigns → Bool
  | nil => true
  | cons p _ rest => p.local && rest.local

/-- A pure body neither assigns to the state nor chooses. An expression can only call functions with such a body. -/
def Stmt.pure : Stmt → Bool
  | skip | mistake | ret | give _ => true
  | seq a b => a.pure && b.pure
  | assign as => as.local
  | ite _ a b => a.pure && b.pure
  | range _ _ body => body.pure
  | call .. | require _ | oneOf .. | never | any .. => false

mutual
/-- All functions that an expression calls are pure. -/
def Expr.ok : Expr → Bool
  | .lit _ | .self | .var _ => true
  | .struct as => as.ok
  | .field e _ => e.ok
  | .prim _ as => as.ok
  | .and a b => a.ok && b.ok
  | .or a b => a.ok && b.ok
  | .each _ _ s body => s.ok && body.pure && body.ok
  | .call as body => as.ok && body.pure && body.ok
def Args.ok : Args → Bool
  | .nil => true
  | .cons _ e rest => e.ok && rest.ok
def Assigns.ok : Assigns → Bool
  | .nil => true
  | .cons _ e rest => e.ok && rest.ok
def Stmt.ok : Stmt → Bool
  | .skip | .mistake | .ret | .never => true
  | .seq a b => a.ok && b.ok
  | .assign as => as.ok
  | .ite c a b => c.ok && a.ok && b.ok
  | .range _ n body => n.ok && body.ok
  | .give e => e.ok
  | .call _ as body => as.ok && body.ok
  | .require c => c.ok
  | .oneOf _ s => s.ok
  | .any a b => a.ok && b.ok
end

end Goint.Model
