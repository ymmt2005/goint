import Goint.Model.Syntax

/-!
# What a model in GointML means

These are programs, so there is a result for each model and each state, and it can be computed. Everything comes to an end, or else Lean would not take these definitions.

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
  | .min, [.int a, .int b] => some (.int (Min.min a b))
  | .max, [.int a, .int b] => some (.int (Max.max a b))
  | .len, [.list s] | .len, [.set s] => some (.int s.length)
  | .listOf, vs => some (.list vs)
  | .elemAt, [.list s, .int (.ofNat i)] => s[i]?
  | .slice, [.list s, .int (.ofNat i), .int (.ofNat j)] => if i ≤ j ∧ j ≤ s.length then some (.list ((s.take j).drop i)) else none
  | .concat, [.list s, .list t] => some (.list (s ++ t))
  | .append, .list s :: vs => some (.list (s ++ vs))
  | .setAt, [.list s, .int (.ofNat i), v] => if i < s.length then some (.list (s.set i v)) else none
  | .setOf, vs => some (.set (ofList vs))
  | .below, [.int n] => some (.set (ofList ((List.range n.toNat).map fun (i : Nat) => .int i)))
  | .all, [.set s] => some (.list s)
  | .has, [.set s, v] => some (.bool (v ∈ s))
  | .union, [.set s, .set t] => some (.set (t.foldr insert s))
  | .intersect, [.set s, .set t] => some (.set (s.filter (· ∈ t)))
  | .minus, [.set s, .set t] => some (.set (s.filter (· ∉ t)))
  | .subsetOf, [.set s, .set t] => some (.bool (s.all (· ∈ t)))
  | .add1, [.set s, v] => some (.set (insert v s))
  | .remove, [.set s, v] => some (.set (s.filter (· ≠ v)))
  | .keys, [.map es] => some (.set (ofList (es.map (·.1))))
  | .hasKey, [.map es, k] => some (.bool (es.lookup k).isSome)
  | .atKey, [.map es, k, zero] => some ((es.lookup k).getD zero)
  | .put, [.map es, k, v] => some (.map (Value.put k v es))
  | .delete, [.map es, k] => some (.map (es.filter (·.1 ≠ k)))
  | .wrap t, [v] => some (.case t v)
  | .is _, [.nil] => some (.bool false)
  | .is t, [.case u _] => some (.bool (t = u))
  | .unwrap _, [.nil, zero] => some zero
  | .unwrap t, [.case u v, zero] => some (if t = u then v else zero)
  | _, _ => none

end Prim

private theorem int64_normal {n : Int} {r : Value} (h : Value.int64 n = some r) : r.Normal := by
  unfold Value.int64 at h; split at h
  · cases h; simp [Value.Normal]
  · cases h

private theorem union_normal {s t : List Value} (hs : Value.Sorted s ∧ ∀ v ∈ s, v.Normal) (ht : ∀ v ∈ t, v.Normal) :
    Value.Sorted (t.foldr Value.insert s) ∧ ∀ v ∈ t.foldr Value.insert s, v.Normal := by
  induction t with
  | nil => exact hs
  | cons w t ih =>
    obtain ⟨h1, h2⟩ := ih fun v hv => ht v (by simp [hv])
    refine ⟨Value.sorted_insert h1, fun v hv => ?_⟩
    rcases Value.mem_insert.mp hv with rfl | hv
    · exact ht _ (by simp)
    · exact h2 v hv

private theorem ofList_normal {vs : List Value} (h : ∀ v ∈ vs, v.Normal) : Value.Sorted (Value.ofList vs) ∧ ∀ v ∈ Value.ofList vs, v.Normal :=
  ⟨Value.sorted_ofList vs, fun v hm => h v (Value.mem_ofList.mp hm)⟩

open Value in
/-- No operator makes a value that is not in the normal form. So `==` compares the contents of sets and maps, see `set_ext` and `map_ext`. -/
theorem Prim.normal {op : Prim} {vs : List Value} {r : Value} (h : op.apply vs = some r) (hv : ∀ v ∈ vs, v.Normal) : r.Normal := by
  unfold Prim.apply at h
  split at h
  all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Normal, normal_elems, normal_entries] at hv
  all_goals try exact int64_normal h
  all_goals try split at h
  all_goals try exact int64_normal h
  all_goals try cases h
  all_goals try simp only [Normal, normal_elems, normal_entries]
  -- What is left is in the order of `Prim.apply`.
  -- listOf
  · simp_all
  -- elemAt
  · exact hv.1 _ (List.mem_of_getElem? h)
  -- slice
  · exact fun v hm => hv.1 v (List.mem_of_mem_take (List.mem_of_mem_drop hm))
  -- concat
  · exact fun v hm => (List.mem_append.mp hm).elim (hv.1 v) (hv.2 v)
  -- append
  · exact fun v hm => (List.mem_append.mp hm).elim (hv.1 v) (hv.2 v)
  -- setAt
  · exact fun v hm => (List.mem_or_eq_of_mem_set hm).elim (hv.1 v) fun e => e ▸ hv.2.2
  -- setOf
  · exact ofList_normal hv
  -- below
  · exact ofList_normal fun v hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; simp [Normal]
  -- all
  · simp_all
  -- union
  · exact union_normal hv.1 hv.2.2
  -- intersect
  · exact ⟨hv.1.1.sublist List.filter_sublist, fun v hm => hv.1.2 v (List.mem_filter.mp hm).1⟩
  -- minus
  · exact ⟨hv.1.1.sublist List.filter_sublist, fun v hm => hv.1.2 v (List.mem_filter.mp hm).1⟩
  -- add1
  · exact ⟨sorted_insert hv.1.1, fun v hm => (mem_insert.mp hm).elim (· ▸ hv.2) (hv.1.2 v)⟩
  -- remove
  · exact ⟨hv.1.1.sublist List.filter_sublist, fun v hm => hv.1.2 v (List.mem_filter.mp hm).1⟩
  -- keys
  · exact ofList_normal fun v hm => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact (hv.2 e he).1
  -- atKey
  · next es k zero =>
    cases hl : es.lookup k with
    | none => simpa [hl] using hv.2.2
    | some v => simpa [hl] using (hv.1.2 _ (mem_of_lookup hl)).2
  -- put
  · exact ⟨keys_put _ _ _ ▸ sorted_insert hv.1.1, fun e hm => (mem_put hm).elim (· ▸ hv.2) (hv.1.2 e)⟩
  -- delete
  · exact ⟨hv.1.1.sublist (List.filter_sublist.map _), fun e hm => hv.1.2 e (List.mem_filter.mp hm).1⟩
  -- wrap
  · exact hv
  -- unwrap, for nil
  · exact hv.2
  -- unwrap, for its own case
  · exact hv.1
  -- unwrap, for another case
  · exact hv.2

/-- The value of a function of package spec that asks about each element, from the elements and the answers. -/
def Each.apply : Each → List Value → List Value → Value
  | forAll, _, answers => .bool (answers.all (· = .bool true))
  | .exists, _, answers => .bool (answers.any (· = .bool true))
  | filter, elems, answers => .set (((elems.zip answers).filter (·.2 = .bool true)).map (·.1))
  | image, _, answers => .set (Value.ofList answers)

/-- The same for the functions that ask about each element of a set. -/
theorem Each.normal {op : Each} {elems answers : List Value} (he : (Value.set elems).Normal) (ha : ∀ v ∈ answers, v.Normal) : (op.apply elems answers).Normal := by
  simp only [Value.Normal, Value.normal_elems] at he
  cases op <;> simp only [Each.apply, Value.Normal, Value.normal_elems]
  case filter =>
    have sub : (((elems.zip answers).filter (·.2 = .bool true)).map (·.1)).Sublist elems := by
      refine (List.filter_sublist.map _).trans ?_
      rw [List.zip, List.map_zipWith]
      clear he ha
      induction elems generalizing answers with
      | nil => simp
      | cons v vs ih => cases answers <;> simp [ih]
    exact ⟨he.1.sublist sub, fun v hm => he.2 v (sub.subset hm)⟩
  case image => exact ofList_normal ha

/-! ## Places -/

namespace Value

/-- The value after a write to the field at the end of a way. -/
def write (new : Value) : List String → Value → Option Value
  | [], _ => some new
  | f :: way, struct fs => do struct (update f (← write new way (← fs.lookup f)) fs)
  | _, _ => none

end Value

/-- The way to a place: the variable where it starts, or none for the state, and the fields from there. -/
def Place.way : Place → Option String × List String
  | self => (none, [])
  | var x => (some x, [])
  | field p f => (p.way.1, p.way.2 ++ [f])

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
  | some x => do return σ.set x (← f ((σ.vars.lookup x).getD (.struct [])))

end Store

/-! ## What an expression and a statement mean -/

/-- How a statement ends. -/
inductive End where
  /-- The next statement follows. -/
  | next (σ : Store)
  /-- The function returns, with a value or without. -/
  | ret (v : Option Value) (σ : Store)
  /-- Go panics, or goes on where a model must not: a number does not fit in an `int`, or a type switch has nothing for nil. -/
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
/-- The value of an expression, or none for a mistake. If a part that is evaluated is a mistake, so is the whole. `each` asks about all elements, also if one of them decides already, so their order does not matter. -/
def Expr.eval : Expr → Store → Option Value
  | .lit v, _ => some v
  | .self, σ => some σ.state
  | .var x, σ => σ.vars.lookup x
  | .struct as, σ => do return .struct (← as.eval σ)
  | .field e f, σ => do
    let .struct fs ← e.eval σ | none
    fs.lookup f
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
/-- The writes of an assignment. All right sides get their values before the first write. -/
def Assigns.eval : Assigns → Store → Option (List ((Option String × List String) × Value))
  | .nil, _ => some []
  | .cons p e rest, σ => do return (p.way, ← e.eval σ) :: (← rest.eval σ)
/-- All ways in which a statement can end. There is none if it is not possible. -/
def Stmt.run : Stmt → Store → List End
  | .skip, σ => [.next σ]
  | .mistake, _ => [.mistake]
  | .seq a b, σ => (a.run σ).flatMap (End.bind b.run)
  | .assign as, σ =>
    match as.eval σ >>= List.foldlM (fun τ ((x, way), v) => τ.change (Value.write v way) x) σ with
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

/-- What a method with the result `spec.Temporal` returns. Its conditions are about the state at any time, and a set gets its value at the beginning. -/
inductive Temporal where
  | eventuallyAlways (p : Expr)
  | leadsTo (p q : Expr)
  /-- `spec.ForEach(set, func(x T) spec.Temporal { return body })`. -/
  | forEach (x : String) (set : Expr) (body : Temporal)

structure Model where
  /-- The zero value of the state. -/
  zero : Value
  /-- The bodies of `Init` and `Step`. -/
  init : Stmt
  step : Stmt
  invariants : List Expr
  /-- What `spec.MustObserve` has in each observation. -/
  observations : List Expr := []
  /-- The properties of a step. They have the state before it as the state, and the one after it in the variable `next`. -/
  steps : List Expr := []
  /-- The marks, which are the variables of `spec.StrongFair` and `spec.WeakFair` in `Step`, and whether each is a strong one. The document calls them promises. -/
  fair : List (String × Bool) := []
  temporal : List Temporal := []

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

/-- Nothing is wrong in any state or step. A step that changes nothing does not count for the properties of a step. -/
structure Right (m : Model) : Prop where
  /-- Something was checked. -/
  possible : ∃ s, m.Reachable s
  init : none ∉ m.init.after m.zero
  step : ∀ s, m.Reachable s → none ∉ m.step.after s
  invariants : ∀ s, m.Reachable s → ∀ i ∈ m.invariants, i.eval ⟨s, []⟩ = some (.bool true)
  steps : ∀ s t, m.Reachable s → some t ∈ m.step.after s → t ≠ s → ∀ p ∈ m.steps, p.eval ⟨s, [("next", t)]⟩ = some (.bool true)

/-! ### What happens in the end -/

/-- What can happen from the beginning on, without an end. At any time, nothing may happen, also forever. -/
structure Behavior (m : Model) where
  state : Nat → Value
  init : some (state 0) ∈ m.init.after m.zero
  step : ∀ n, state (n + 1) = state n ∨ some (state (n + 1)) ∈ m.step.after (state n)

/-- `Step` can lead from s to t in a way that has given the variable x of a mark the value v. A step that changes nothing has no mark. -/
def marks (m : Model) (x : String) (v s t : Value) : Bool :=
  t ≠ s && (m.step.run ⟨s, []⟩).any fun
    | .next σ | .ret _ σ => σ.state = t && σ.vars.lookup x = some v
    | .mistake => false

/-- A step with this mark is possible. -/
def Can (m : Model) (x : String) (v s : Value) : Prop := ∃ t, m.marks x v s t

/-- What is possible again and again happens again and again, for each mark and each value of it. For a weak one, it has to be possible all the time from some point on. -/
def Fair (m : Model) (b : Behavior m) : Prop := ∀ x strong, (x, strong) ∈ m.fair → ∀ v,
  (if strong then ∀ n, ∃ k, n ≤ k ∧ m.Can x v (b.state k) else ∃ n, ∀ k, n ≤ k → m.Can x v (b.state k)) →
    ∀ n, ∃ k, n ≤ k ∧ m.marks x v (b.state k) (b.state (k + 1))

end Model

namespace Temporal

/-- The value of a condition at the time n. -/
def valueAt (p : Expr) (vars : List (String × Value)) (b : Nat → Value) (n : Nat) : Option Value := p.eval ⟨b n, vars⟩

/-- No condition is a mistake at any time. -/
def defined : Temporal → List (String × Value) → (Nat → Value) → Prop
  | eventuallyAlways p, vars, b => ∀ n, valueAt p vars b n ≠ none
  | leadsTo p q, vars, b => ∀ n, valueAt p vars b n ≠ none ∧ valueAt q vars b n ≠ none
  | forEach x set body, vars, b => ∃ elems, set.eval ⟨b 0, vars⟩ = some (.set elems) ∧ ∀ v ∈ elems, body.defined (Value.update x v vars) b

/-- What a property says about all that happens from the beginning on. The set of `forEach` has its value from the first state. -/
def holds : Temporal → List (String × Value) → (Nat → Value) → Prop
  | eventuallyAlways p, vars, b => ∃ n, ∀ k, n ≤ k → valueAt p vars b k = some (.bool true)
  | leadsTo p q, vars, b => ∀ n, valueAt p vars b n = some (.bool true) → ∃ k, n ≤ k ∧ valueAt q vars b k = some (.bool true)
  | forEach x set body, vars, b => ∀ elems, set.eval ⟨b 0, vars⟩ = some (.set elems) → ∀ v ∈ elems, body.holds (Value.update x v vars) b

end Temporal

namespace Model

/-- A temporal property is true for everything fair that can happen. A mistake counts also if it is not fair. -/
def Keeps (m : Model) (t : Temporal) : Prop := ∀ b : Behavior m, t.defined [] b.state ∧ (m.Fair b → t.holds [] b.state)

/-- When goint may say `[ok]`: some state has each observation as well, and none is a mistake in any state. And each temporal property is true. -/
structure Ok (m : Model) : Prop extends m.Right where
  observed : ∀ o ∈ m.observations, ∃ s, m.Reachable s ∧ o.eval ⟨s, []⟩ = some (.bool true)
  observable : ∀ s, m.Reachable s → ∀ o ∈ m.observations, o.eval ⟨s, []⟩ ≠ none
  temporal : ∀ t ∈ m.temporal, m.Keeps t

end Model
end Goint.Model
