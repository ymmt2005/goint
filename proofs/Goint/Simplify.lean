import Goint.Formula

/-!
# Problems, and how goint simplifies them

This is the first half of the section "Cases" of docs/temporal.md. The rules are in Checker.lean. All of it is code, as in internal/temporal/terms.go, with a proof that no value changes.
-/

namespace Goint
namespace Formula

/-- The formula for a truth value. -/
def const : Bool → Formula
  | true => and []
  | false => or []

/-- `mkNot` and the others below put an operator in front of simplified formulas, and simplify the result. -/
def mkNot : Formula → Formula
  | and [] => or []
  | or [] => and []
  | not a => a
  | a => not a

/-- One formula stands for itself, and needs no `and` or `or`. -/
def unlessOne (op : List Formula → Formula) : List Formula → Formula
  | [a] => a
  | as => op as

def mkAnd (as : List Formula) : Formula :=
  if const false ∈ as then const false else unlessOne and (as.filter (· ≠ const true))

def mkOr (as : List Formula) : Formula :=
  if const true ∈ as then const true else unlessOne or (as.filter (· ≠ const false))

mutual
def mkAlways (a : Formula) : Formula :=
  if a.steady then a else match a with
    | always b => always b
    | not b => mkNot (mkEventually b)
    | a => always a

def mkEventually (a : Formula) : Formula :=
  if a.steady then a else match a with
    | eventually b => eventually b
    | not b => mkNot (mkAlways b)
    | a => eventually a
end

/-- The simplified formula. -/
def simplify : Formula → Formula
  | cond c => cond c
  | not a => mkNot a.simplify
  | and as => mkAnd (as.map fun a => a.simplify)
  | or as => mkOr (as.map fun a => a.simplify)
  | always a => mkAlways a.simplify
  | eventually a => mkEventually a.simplify

/-- The formula with true or false in place of another one, wherever that occurs. -/
def replace (f old : Formula) (value : Bool) : Formula :=
  if f = old then const value else match f with
    | cond c => cond c
    | not a => mkNot (a.replace old value)
    | and as => mkAnd (as.map fun a => a.replace old value)
    | or as => mkOr (as.map fun a => a.replace old value)
    | always a => mkAlways (a.replace old value)
    | eventually a => mkEventually (a.replace old value)

section
variable (w : Nat → Nat → Prop) (n : Nat)

@[simp] theorem holds_const (v : Bool) : (const v).holds w n ↔ v = true := by cases v <;> simp [const]

@[simp] theorem holds_mkNot (a : Formula) : (mkNot a).holds w n ↔ ¬ a.holds w n := by
  unfold mkNot; split <;> simp

theorem holds_unlessOne {op : List Formula → Formula} {as : List Formula} {p : Prop} (one : ∀ a, as = [a] → (a.holds w n ↔ p)) (all : (op as).holds w n ↔ p) :
    (unlessOne op as).holds w n ↔ p := by
  unfold unlessOne; split
  · exact one _ rfl
  · exact all

@[simp] theorem holds_mkAnd (as : List Formula) : (mkAnd as).holds w n ↔ ∀ a ∈ as, a.holds w n := by
  unfold mkAnd; split
  next h => simp only [holds_const, Bool.false_eq_true, false_iff]; exact fun x => by simpa using x _ h
  next =>
    have key : (∀ a ∈ as.filter (· ≠ const true), a.holds w n) ↔ ∀ a ∈ as, a.holds w n := by
      simp only [List.mem_filter, decide_eq_true_eq, and_imp]
      exact forall₂_congr fun a _ => ⟨fun h => by by_cases e : a = const true <;> simp_all, fun h _ => h⟩
    exact holds_unlessOne w n (fun a e => by rw [← key, e]; simp) (by rw [← key, holds_and])

@[simp] theorem holds_mkOr (as : List Formula) : (mkOr as).holds w n ↔ ∃ a ∈ as, a.holds w n := by
  unfold mkOr; split
  next h => simp only [holds_const, true_iff]; exact ⟨_, h, by simp⟩
  next =>
    have key : (∃ a ∈ as.filter (· ≠ const false), a.holds w n) ↔ ∃ a ∈ as, a.holds w n := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact exists_congr fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun e => by simp [e] at h⟩, h.2⟩⟩
    exact holds_unlessOne w n (fun a e => by rw [← key, e]; simp) (by rw [← key, holds_or])
end

/-- A property of the elements of a list `as.map f`. The library has only the one for `∀`. -/
theorem exists_map {as : List α} {f : α → β} {p : β → Prop} {q : α → Prop} (h : ∀ a ∈ as, (p (f a) ↔ q a)) : (∃ b ∈ as.map f, p b) ↔ ∃ a ∈ as, q a := by
  constructor
  · rintro ⟨_, hb, x⟩; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; exact ⟨a, ha, (h a ha).1 x⟩
  · rintro ⟨a, ha, x⟩; exact ⟨f a, List.mem_map_of_mem ha, (h a ha).2 x⟩

theorem always_steady {a : Formula} (h : a.steady) (w n) : (always a).holds w n ↔ a.holds w n := by
  simp only [holds_always]
  exact ⟨fun x => x n (Nat.le_refl n), fun x m _ => (steady_same h w n m).1 x⟩

theorem eventually_steady {a : Formula} (h : a.steady) (w n) : (eventually a).holds w n ↔ a.holds w n := by
  simp only [holds_eventually]
  exact ⟨fun ⟨m, _, x⟩ => (steady_same h w n m).2 x, fun x => ⟨n, Nat.le_refl n, x⟩⟩

theorem holds_mk (a : Formula) (w) :
    (∀ n, (mkAlways a).holds w n ↔ (always a).holds w n) ∧ ∀ n, (mkEventually a).holds w n ↔ (eventually a).holds w n := by
  induction a using ind with
  | not a ih =>
    rw [mkAlways, mkEventually]; split
    next h => exact ⟨fun n => (always_steady h w n).symm, fun n => (eventually_steady h w n).symm⟩
    next => simp [ih]
  | _ =>
    unfold mkAlways mkEventually; split
    next h => exact ⟨fun n => (always_steady h w n).symm, fun n => (eventually_steady h w n).symm⟩
    next =>
      simp only [holds_always, holds_eventually, implies_true, and_true, true_and]
      try first
        | exact fun n => ⟨fun h m hm k hk => h k (by omega), fun h m hm => h m hm m (Nat.le_refl m)⟩
        | exact fun n => ⟨fun ⟨m, hm, x⟩ => ⟨m, hm, m, Nat.le_refl m, x⟩, fun ⟨m, hm, k, hk, x⟩ => ⟨k, by omega, x⟩⟩

@[simp] theorem holds_mkAlways (a w n) : (mkAlways a).holds w n ↔ ∀ m, n ≤ m → a.holds w m := by
  simpa using (holds_mk a w).1 n

@[simp] theorem holds_mkEventually (a w n) : (mkEventually a).holds w n ↔ ∃ m, n ≤ m ∧ a.holds w m := by
  simpa using (holds_mk a w).2 n

/-- Simplifying changes no value. -/
@[simp] theorem holds_simplify (f : Formula) (w n) : f.simplify.holds w n ↔ f.holds w n := by
  induction f using ind generalizing n with
  | cond => simp [simplify]
  | not a ih => simp [simplify, ih]
  | and as ih => simp only [simplify, holds_mkAnd, holds_and]; simpa using forall₂_congr fun a ha => ih a ha n
  | or as ih => simp only [simplify, holds_mkOr, holds_or]; exact exists_map fun a ha => ih a ha n
  | always a ih => simp [simplify, ih]
  | eventually a ih => simp [simplify, ih]

/-- If a formula has the same value everywhere, this value can take its place. -/
theorem holds_replace {old : Formula} {v : Bool} {w} (h : ∀ n, old.holds w n ↔ v = true) (f : Formula) (n) :
    (f.replace old v).holds w n ↔ f.holds w n := by
  induction f using ind generalizing n with
  | cond => unfold replace; split <;> simp_all
  | not a ih => unfold replace; split <;> simp_all
  | and as ih =>
    unfold replace; split
    next e => rw [e]; simp [h]
    next => simp only [holds_mkAnd, holds_and]; simpa using forall₂_congr fun a ha => ih a ha n
  | or as ih =>
    unfold replace; split
    next e => rw [e]; simp [h]
    next => simp only [holds_mkOr, holds_or]; exact exists_map fun a ha => ih a ha n
  | always a ih => unfold replace; split <;> simp_all
  | eventually a ih => unfold replace; split <;> simp_all

end Formula

/-- A formula with the value that it should have. -/
abbrev Want := Formula × Bool

/-- The formula has its value at the first place of a behavior. -/
def Want.holds (w : Nat → Nat → Prop) (x : Want) : Prop := x.1.holds w 0 ↔ x.2 = true

/-- A problem: a behavior should give all these formulas their values. A note has the same form. -/
abbrev Problem := List Want

def Problem.Solved (p : Problem) (w : Nat → Nat → Prop) : Prop := ∀ x ∈ p, Want.holds w x

/-- A behavior matters for a problem if it is not one for which all formulas of a note have their values. -/
def Matters (notes : List Problem) (w : Nat → Nat → Prop) : Prop := ∀ note ∈ notes, ¬ note.Solved w

/-- The problem that a formula has a value: `not` is gone, an `and` that should be true is its parts, and so is an `or` that should be false. -/
def split : Formula → Bool → Problem
  | .not a, v => split a !v
  | .and as, true => as.flatMap fun a => split a true
  | .or as, false => as.flatMap fun a => split a false
  | f, v => [(f, v)]

/-- `split` for each formula of a problem. -/
def flatten (p : Problem) : Problem := p.flatMap fun x => split x.1 x.2

theorem solved_cons {x : Want} {p : Problem} {w} : Problem.Solved (x :: p) w ↔ x.holds w ∧ p.Solved w := by simp [Problem.Solved]

theorem solved_append {p q : Problem} {w} : Problem.Solved (p ++ q) w ↔ p.Solved w ∧ q.Solved w := by
  simp [Problem.Solved, or_imp, forall_and]

theorem solved_flatMap {as : List α} {f : α → Problem} {w} : Problem.Solved (as.flatMap f) w ↔ ∀ a ∈ as, (f a).Solved w := by
  simp only [Problem.Solved, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h a ha x hx => h x a ha hx, fun h x a ha hx => h a ha x hx⟩

theorem solved_split (f : Formula) (v : Bool) (w) : (split f v).Solved w ↔ (f.holds w 0 ↔ v = true) := by
  induction f using Formula.ind generalizing v with
  | not a ih => rw [split, ih]; cases v <;> simp
  | and as ih =>
    cases v with
    | true => rw [split, solved_flatMap]; simpa using forall₂_congr fun a ha => by simpa using ih a ha true
    | false => simp [split, Problem.Solved, Want.holds]
  | or as ih =>
    cases v with
    | false => rw [split, solved_flatMap]; simpa using forall₂_congr fun a ha => by simpa using ih a ha false
    | true => simp [split, Problem.Solved, Want.holds]
  | _ => simp [split, Problem.Solved, Want.holds]

/-- Both problems have the same solutions. -/
theorem solved_flatten (p : Problem) (w) : (flatten p).Solved w ↔ p.Solved w := by
  rw [flatten, solved_flatMap]; simp only [solved_split]; exact Iff.rfl

end Goint
