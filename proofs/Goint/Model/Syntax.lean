import Goint.Model.Value

/-!
# Syntax of a model in Go

The section "From Go to Lean" of docs/go-models.md has a table from Go to these trees. It is what is left of a model after `go/types` has found no mistake, with these changes:

- Each name stands for one variable, so there are no scopes.
- A call has the body of its function in it. No function calls itself, so this comes to an end.
- What can be written with something else is not here, such as `switch` and `x++`.
-/

namespace Goint.Model

/-- The operators of Go and the functions of package spec that need only the values of their arguments. -/
inductive Prim where
  | not | neg | add | sub | mul | quo | rem | eq | lt | le
  | setOf | below | has | with | without | union | intersect | minus | subsetOf | equal | size
  | keys | len
  /-- A map with one more key. It is a mistake if the key is there already. A literal of a map is made of these. -/
  | put
deriving Repr, DecidableEq

/-- The functions of package spec that take a function and ask it about each element of a set. -/
inductive Each where
  | forAll | exists | filter | map
deriving Repr, DecidableEq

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
  /-- `m[k]`. The zero value is that of the type of the elements. -/
  | index (m k : Expr) (zero : Value)
  /-- The `ok` in `v, ok := m[k]`. -/
  | found (m k : Expr)
  | prim (op : Prim) (args : Args)
  | and (a b : Expr)
  | or (a b : Expr)
  /-- The body is that of a function literal with the parameter x. -/
  | each (op : Each) (x : String) (set : Expr) (body : Stmt)
  /-- A call of a function with a result. The names are its parameters. -/
  | call (args : Args) (body : Stmt)
/-- Expressions with names, for which some uses have none. -/
inductive Args where
  | nil
  | cons (name : String) (e : Expr) (rest : Args)
/-- What can be on the left side of an assignment. -/
inductive Place where
  | self
  | var (x : String)
  | field (p : Place) (f : String)
  | key (p : Place) (k : Expr)
inductive Assigns where
  | nil
  | cons (p : Place) (e : Expr) (rest : Assigns)
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  /-- `p1, p2 = e1, e2`, and also `:=` and `var`. -/
  | assign (as : Assigns)
  | delete (p : Place) (k : Expr)
  | ite (cond : Expr) (yes no : Stmt)
  /-- `for x := range n`. -/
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
  | key p _ => p.local

def Assigns.local : Assigns → Bool
  | nil => true
  | cons p _ rest => p.local && rest.local

/-- A pure body neither assigns to the state, nor deletes from it, nor chooses. An expression can only call functions with such a body. -/
def Stmt.pure : Stmt → Bool
  | skip | ret | give _ => true
  | seq a b => a.pure && b.pure
  | assign as => as.local
  | delete p _ => p.local
  | ite _ a b => a.pure && b.pure
  | range _ _ body => body.pure
  | call .. | require _ | oneOf .. | never | any .. => false

mutual
/-- All functions that an expression calls are pure. -/
def Expr.ok : Expr → Bool
  | .lit _ | .self | .var _ => true
  | .struct as => as.ok
  | .field e _ => e.ok
  | .index m k _ => m.ok && k.ok
  | .found m k => m.ok && k.ok
  | .prim _ as => as.ok
  | .and a b => a.ok && b.ok
  | .or a b => a.ok && b.ok
  | .each _ _ s body => s.ok && body.pure && body.ok
  | .call as body => as.ok && body.pure && body.ok
def Args.ok : Args → Bool
  | .nil => true
  | .cons _ e rest => e.ok && rest.ok
def Place.ok : Place → Bool
  | .self | .var _ => true
  | .field p _ => p.ok
  | .key p k => p.ok && k.ok
def Assigns.ok : Assigns → Bool
  | .nil => true
  | .cons p e rest => p.ok && e.ok && rest.ok
def Stmt.ok : Stmt → Bool
  | .skip | .ret | .never => true
  | .seq a b => a.ok && b.ok
  | .assign as => as.ok
  | .delete p k => p.ok && k.ok
  | .ite c a b => c.ok && a.ok && b.ok
  | .range _ n body => n.ok && body.ok
  | .give e => e.ok
  | .call _ as body => as.ok && body.ok
  | .require c => c.ok
  | .oneOf _ s => s.ok
  | .any a b => a.ok && b.ok
end

end Goint.Model
