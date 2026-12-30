import Goint.Model.Syntax

/-!
# What a model in Go means

This is the section "Meaning" of docs/go-models.md. They are programs, so there is a result for each model and each state, and it can be computed. Everything comes to an end, or else Lean would not take these definitions.

The functions have no result (`none`) if goint would stop with a mistake, and also if `go/types` would not have accepted the model. Here, nothing tells the two apart.
-/

namespace Goint.Model

/-! ## Operators -/

namespace Prim
open Value (int64 ofList insert)

/-- The value of an operator. Division rounds towards zero as in Go, and `%` has the sign of the left side. -/
def apply : Prim → List Value → Option Value
  | .not, [.bool a] => some (.bool !a)
  | .neg, [.int a] => int64 (-a)
  | .add, [.int a, .int b] => int64 (a + b)
  | .sub, [.int a, .int b] => int64 (a - b)
  | .mul, [.int a, .int b] => int64 (a * b)
  | .quo, [.int a, .int b] => if b = 0 then none else int64 (a.tdiv b)
  | .rem, [.int a, .int b] => if b = 0 then none else int64 (a.tmod b)
  | .eq, [a, b] => some (.bool (a = b))
  | .lt, [.int a, .int b] => some (.bool (a < b))
  | .le, [.int a, .int b] => some (.bool (a ≤ b))
  | .setOf, vs => some (.set (ofList vs))
  | .below, [.int n] => some (.set (ofList ((List.range n.toNat).map fun (i : Nat) => .int i)))
  | .has, [.set s, v] => some (.bool (v ∈ s))
  | .with, [.set s, v] => some (.set (insert v s))
  | .without, [.set s, v] => some (.set (s.filter (· ≠ v)))
  | .union, [.set s, .set t] => some (.set (t.foldr insert s))
  | .intersect, [.set s, .set t] => some (.set (s.filter (· ∈ t)))
  | .minus, [.set s, .set t] => some (.set (s.filter (· ∉ t)))
  | .subsetOf, [.set s, .set t] => some (.bool (s.all (· ∈ t)))
  | .equal, [.set s, .set t] => some (.bool (s.all (· ∈ t) && t.all (· ∈ s)))
  | .size, [.set s] => some (.int s.length)
  | .keys, [.map es] => some (.set (ofList (es.map (·.1))))
  | .keys, [.nil] => some (.set [])
  | .len, [.map es] => some (.int es.length)
  | .len, [.nil] => some (.int 0)
  | .put, [.map es, k, v] => if (es.lookup k).isSome then none else some (.map (Value.put k v es))
  | _, _ => none

end Prim

/-- The value of a function of package spec that asks about each element, from the elements and the answers. -/
def Each.apply : Each → List Value → List Value → Value
  | forAll, _, answers => .bool (answers.all (· = .bool true))
  | .exists, _, answers => .bool (answers.any (· = .bool true))
  | filter, elems, answers => .set (((elems.zip answers).filter (·.2 = .bool true)).map (·.1))
  | map, _, answers => .set (Value.ofList answers)

/-! ## Places -/

/-- A step of the way from a variable to a place in it. -/
inductive Sel where
  | field (f : String)
  | key (k : Value)

namespace Value

/-- `m[k]`. Nobody has to make a map before reading it. -/
def index (m k zero : Value) : Option Value :=
  match m with
  | map es => some ((es.lookup k).getD zero)
  | nil => some zero
  | _ => none

def found (m k : Value) : Option Value :=
  match m with
  | map es => some (bool (es.lookup k).isSome)
  | nil => some (bool false)
  | _ => none

/-- The value after a write to a place in it. There is none if a map on the way is nil. If the way goes on after a key that is not there, it leads to a nil map as well, since the zero value has no other maps. -/
def write (new : Value) : List Sel → Value → Option Value
  | [], _ => some new
  | .field f :: way, struct fs => do struct (update f (← write new way (← fs.lookup f)) fs)
  | .key k :: [], map es => some (map (put k new es))
  | .key k :: way, map es => do map (put k (← write new way (← es.lookup k)) es)
  | _, _ => none

/-- The value after `delete` of a key from the map at a place in it. It does nothing if the map is nil. -/
def erase (k : Value) : List Sel → Value → Option Value
  | [], map es => some (map (es.filter (·.1 ≠ k)))
  | [], nil => some nil
  | .field f :: way, struct fs => do struct (update f (← erase k way (← fs.lookup f)) fs)
  | .key l :: way, map es =>
    match es.lookup l with
    | some v => do map (put l (← erase k way v) es)
    | none => some (map es)
  | .key _ :: _, nil => some nil
  | _, _ => none

end Value

/-! ## The state and the local variables -/

structure Store where
  /-- A struct with the fields of the model. -/
  state : Value
  vars : List (String × Value)
deriving DecidableEq, Repr

namespace Store

def set (σ : Store) (x : String) (v : Value) : Store := { σ with vars := Value.update x v σ.vars }

/-- Changes the value at the start of a place: a variable, or the state for none. A variable that is not there yet gets its first value. -/
def change (σ : Store) (f : Value → Option Value) : Option String → Option Store
  | none => do return { σ with state := ← f σ.state }
  | some x => do return σ.set x (← f ((σ.vars.lookup x).getD .nil))

end Store

/-! ## What an expression and a statement mean -/

/-- How a statement ends. -/
inductive End where
  /-- The next statement follows. -/
  | next (σ : Store)
  /-- The function returns, with a value or without. -/
  | ret (v : Option Value) (σ : Store)
  /-- Go panics, or a number does not fit in an `int`. -/
  | mistake
deriving DecidableEq, Repr

/-- What follows a statement: only `next` goes on. -/
def End.bind (f : Store → List End) : End → List End
  | next σ => f σ
  | e => [e]

/-- After a call as a statement, the caller has its own variables again. -/
def End.leave (vars : List (String × Value)) : End → End
  | next σ | ret _ σ => next ⟨σ.state, vars⟩
  | mistake => mistake

/-- After a function literal of `spec.Any`. It has the variables of the function around it. -/
def End.endWay : End → End
  | next σ | ret _ σ => next σ
  | mistake => mistake

/-- The value that a pure function returns. It ends in exactly one way, see `pure_run`. -/
def result : List End → Option Value
  | [.ret v _] => v
  | _ => none

mutual
/-- The value of an expression, or none for a mistake. -/
def Expr.eval : Expr → Store → Option Value
  | .lit v, _ => some v
  | .self, σ => some σ.state
  | .var x, σ => σ.vars.lookup x
  | .struct as, σ => do return .struct (← as.eval σ)
  | .field e f, σ => do
    let .struct fs ← e.eval σ | none
    fs.lookup f
  | .index m k zero, σ => do (← m.eval σ).index (← k.eval σ) zero
  | .found m k, σ => do (← m.eval σ).found (← k.eval σ)
  | .prim op as, σ => do op.apply ((← as.eval σ).map (·.2))
  | .and a b, σ => do if (← a.eval σ) = .bool true then b.eval σ else return .bool false
  | .or a b, σ => do if (← a.eval σ) = .bool true then return .bool true else b.eval σ
  | .each op x s body, σ => do
    let .set elems ← s.eval σ | none
    return op.apply elems (← elems.mapM fun v => result (body.run (σ.set x v)))
  | .call as body, σ => do result (body.run ⟨σ.state, ← as.eval σ⟩)
def Args.eval : Args → Store → Option (List (String × Value))
  | .nil, _ => some []
  | .cons x e rest, σ => do return (x, ← e.eval σ) :: (← rest.eval σ)
/-- The way to a place. The keys get their values here. -/
def Place.eval : Place → Store → Option (Option String × List Sel)
  | .self, _ => some (none, [])
  | .var x, _ => some (some x, [])
  | .field p f, σ => do let (x, way) ← p.eval σ; return (x, way ++ [.field f])
  | .key p k, σ => do let (x, way) ← p.eval σ; return (x, way ++ [.key (← k.eval σ)])
/-- The writes of an assignment. All keys and all right sides get their values before the first write. -/
def Assigns.eval : Assigns → Store → Option (List ((Option String × List Sel) × Value))
  | .nil, _ => some []
  | .cons p e rest, σ => do return (← p.eval σ, ← e.eval σ) :: (← rest.eval σ)
/-- All ways in which a statement can end. There is none if it is not possible. -/
def Stmt.run : Stmt → Store → List End
  | .skip, σ => [.next σ]
  | .seq a b, σ => (a.run σ).flatMap (End.bind b.run)
  | .assign as, σ =>
    match as.eval σ >>= List.foldlM (fun τ ((x, way), v) => τ.change (Value.write v way) x) σ with
    | some τ => [.next τ]
    | none => [.mistake]
  | .delete p k, σ =>
    match (do let (x, way) ← p.eval σ; σ.change (Value.erase (← k.eval σ) way) x) with
    | some τ => [.next τ]
    | none => [.mistake]
  | .ite c a b, σ =>
    match c.eval σ with
    | some (.bool true) => a.run σ
    | some (.bool false) => b.run σ
    | _ => [.mistake]
  | .range x n body, σ =>
    match n.eval σ with
    | some (.int n) => (List.range n.toNat).foldl (fun ends (i : Nat) => ends.flatMap (End.bind fun τ => body.run (τ.set x (.int i)))) [.next σ]
    | _ => [.mistake]
  | .ret, σ => [.ret none σ]
  | .give e, σ =>
    match e.eval σ with
    | some v => [.ret (some v) σ]
    | none => [.mistake]
  | .call _ as body, σ =>
    match as.eval σ with
    | some params => (body.run ⟨σ.state, params⟩).map (End.leave σ.vars)
    | none => [.mistake]
  | .require c, σ =>
    match c.eval σ with
    | some (.bool true) => [.next σ]
    | some (.bool false) => []
    | _ => [.mistake]
  | .oneOf x s, σ =>
    match s.eval σ with
    | some (.set elems) => elems.map fun v => .next (σ.set x v)
    | _ => [.mistake]
  | .never, _ => []
  | .any way rest, σ => (way.run σ).map End.endWay ++ rest.run σ
end

/-! ## What a model means -/

structure Model where
  /-- The zero value of the state. -/
  zero : Value
  /-- The bodies of `Init` and `Step`. -/
  init : Stmt
  step : Stmt
  invariants : List Expr

/-- The state after a function has ended, or none for a mistake. -/
def End.state : End → Option Value
  | next σ | ret _ σ => some σ.state
  | mistake => none

/-- What a function can make of a state. -/
def Stmt.after (body : Stmt) (s : Value) : List (Option Value) := (body.run ⟨s, []⟩).map End.state

namespace Model

inductive Reachable (m : Model) : Value → Prop where
  | init {s} : some s ∈ m.init.after m.zero → Reachable m s
  | step {s t} : Reachable m s → some t ∈ m.step.after s → Reachable m t

/-- When goint may say `[ok]`. -/
structure Right (m : Model) : Prop where
  /-- Something was checked. -/
  possible : ∃ s, m.Reachable s
  init : none ∉ m.init.after m.zero
  step : ∀ s, m.Reachable s → none ∉ m.step.after s
  invariants : ∀ s, m.Reachable s → ∀ i ∈ m.invariants, i.eval ⟨s, []⟩ = some (.bool true)

end Model
end Goint.Model
