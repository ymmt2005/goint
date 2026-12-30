import Goint.Simplify

/-!
# Graphs, their behaviors, and conditions that never come back

These are the sections "Behaviors" and "Conditions that never come back" of docs/temporal.md, with Theorem 5.
-/

namespace Goint

/-- The states and the steps of a spec. `cond s t c` says that the condition c is true for the step from s to t. -/
structure Graph where
  State : Type
  initial : State → Prop
  step : State → State → Prop
  /-- Nothing happens in this step, or something that the spec does not talk about. -/
  stay : ∀ s, step s s
  cond : State → State → Nat → Prop

/-- An infinite sequence of states that begins in an initial one, and in which each state and the next one are a step. -/
structure Behavior (g : Graph) where
  state : Nat → g.State
  initial : g.initial (state 0)
  step : ∀ n, g.step (state n) (state (n + 1))

/-- The conditions that are true at each place. -/
def Behavior.trace {g : Graph} (b : Behavior g) (n c : Nat) : Prop := g.cond (b.state n) (b.state (n + 1)) c

/-- A property holds if it is true at the first place of every behavior. -/
def Holds (g : Graph) (property : Formula) : Prop := ∀ b : Behavior g, property.holds b.trace 0

namespace Formula

/-- The value of a formula for one step. It follows from the conditions of the step, and from the values of the formulas that begin with a temporal operator. -/
def eval (cond : Nat → Prop) (bit : Formula → Prop) : Formula → Prop
  | .cond c => cond c
  | not a => ¬ a.eval cond bit
  | and as => ∀ a ∈ as, a.eval cond bit
  | or as => ∃ a, ∃ _ : a ∈ as, a.eval cond bit
  | always a => bit (always a)
  | eventually a => bit (eventually a)
termination_by f => f

section
variable (cond : Nat → Prop) (bit : Formula → Prop)
@[simp] theorem eval_cond : (Formula.cond c).eval cond bit ↔ cond c := by rw [eval]
@[simp] theorem eval_not : (not a).eval cond bit ↔ ¬ a.eval cond bit := by rw [eval]
@[simp] theorem eval_and : (and as).eval cond bit ↔ ∀ a ∈ as, a.eval cond bit := by rw [eval]
@[simp] theorem eval_or : (or as).eval cond bit ↔ ∃ a ∈ as, a.eval cond bit := by simp [eval]
@[simp] theorem eval_always : (always a).eval cond bit ↔ bit (always a) := by rw [eval]
@[simp] theorem eval_eventually : (eventually a).eval cond bit ↔ bit (eventually a) := by rw [eval]
end

/-- If each bit is the value of its formula, `eval` gives the value of every formula. -/
theorem eval_holds (w n) (f : Formula) : f.eval (w n) (fun a => a.holds w n) ↔ f.holds w n := by
  induction f using ind with
  | not a ih => simp [ih]
  | and as ih => simp only [eval_and, holds_and]; exact forall₂_congr ih
  | or as ih => simp only [eval_or, holds_or]; exact exists_congr fun a => and_congr_right fun ha => ih a ha
  | _ => simp

/-- A formula without temporal operators, which is a condition as well. -/
def plain : Formula → Bool
  | cond _ => true
  | not a => a.plain
  | and as => as.all fun a => a.plain
  | or as => as.all fun a => a.plain
  | always _ => false
  | eventually _ => false

@[simp] theorem plain_and : (and as).plain = as.all plain := by simp [plain]
@[simp] theorem plain_or : (or as).plain = as.all plain := by simp [plain]

/-- A formula without temporal operators needs no bits. -/
theorem eval_plain {f : Formula} (h : f.plain) (cond bit bit') : f.eval cond bit ↔ f.eval cond bit' := by
  induction f using ind with
  | not a ih => simp [ih (by simpa [plain] using h)]
  | and as ih =>
    simp only [plain_and, List.all_eq_true] at h
    simp only [eval_and]; exact forall₂_congr fun a ha => ih a ha (h a ha)
  | or as ih =>
    simp only [plain_or, List.all_eq_true] at h
    simp only [eval_or]; exact exists_congr fun a => and_congr_right fun ha => ih a ha (h a ha)
  | cond => simp
  | _ => simp [plain] at h

end Formula

namespace Graph
variable (g : Graph)

/-- The value of a formula without temporal operators for a step. -/
def value (f : Formula) (s t : g.State) : Prop := f.eval (g.cond s t) fun _ => False

/-- The formula is about the state: it has the same value for all steps from there. -/
def AboutState (f : Formula) : Prop := ∀ s t t', g.step s t → g.step s t' → (g.value f s t ↔ g.value f s t')

/-- No step leads from a state in which the condition is false to one in which it is true. -/
def NeverComes (c : Formula) : Prop := g.AboutState c ∧ ∀ s t u, g.step s t → g.step t u → g.value c t u → g.value c s t

/-- No step leads from a state in which the condition is true to one in which it is false. So `not c` never comes back. -/
def NeverGoes (c : Formula) : Prop := g.AboutState c ∧ ∀ s t u, g.step s t → g.step t u → g.value c s t → g.value c t u

end Graph

theorem Behavior.value_holds {g : Graph} (b : Behavior g) {c : Formula} (h : c.plain) (n) :
    g.value c (b.state n) (b.state (n + 1)) ↔ c.holds b.trace n :=
  (Formula.eval_plain h _ _ _).trans (Formula.eval_holds b.trace n c)

/-- If c never comes back and is true at a place, it is true at all places before. -/
theorem was_true {g : Graph} (b : Behavior g) {c : Formula} (h : c.plain) (never : g.NeverComes c) {n m} (le : n ≤ m) :
    c.holds b.trace m → c.holds b.trace n := by
  induction le with
  | refl => exact id
  | step _ ih =>
    intro x
    refine ih ?_
    rw [← b.value_holds h] at x ⊢
    exact never.2 _ _ _ (b.step _) (b.step _) x

/-- If `not c` never comes back and c is true at a place, it is true at all later ones. -/
theorem stays_true {g : Graph} (b : Behavior g) {c : Formula} (h : c.plain) (never : g.NeverGoes c) {n m} (le : n ≤ m) :
    c.holds b.trace n → c.holds b.trace m := by
  induction le with
  | refl => exact id
  | step _ ih =>
    intro x
    have x := ih x
    rw [← b.value_holds h] at x ⊢
    exact never.2 _ _ _ (b.step _) (b.step _) x

namespace Formula
variable {g : Graph} (b : Behavior g) {c : Formula} (h : c.plain) (n : Nat)
include h

/-- **Theorem 5**, 1: if c never comes back, `always(c)` is true if and only if `eventually(always(c))` is. -/
theorem always_settled (never : g.NeverComes c) : (always c).holds b.trace n ↔ (eventually (always c)).holds b.trace n := by
  simp only [holds_always, holds_eventually]
  exact ⟨fun x => ⟨n, Nat.le_refl n, x⟩,
    fun ⟨m, _, x⟩ k _ => was_true b h never (Nat.le_max_left k m) (x _ (Nat.le_max_right k m))⟩

/-- **Theorem 5**, 2: if `not(c)` never comes back, `eventually(c)` is true if and only if `always(eventually(c))` is. -/
theorem eventually_settled (never : g.NeverGoes c) : (eventually c).holds b.trace n ↔ (always (eventually c)).holds b.trace n := by
  simp only [holds_always, holds_eventually]
  exact ⟨fun ⟨m, _, x⟩ k _ => ⟨max k m, Nat.le_max_left k m, stays_true b h never (Nat.le_max_right k m) x⟩,
    fun x => x n (Nat.le_refl n)⟩

/-- **Theorem 5**, 3: if neither of them ever comes back, c is true if and only if `always(eventually(c))` is. -/
theorem settled (comes : g.NeverComes c) (goes : g.NeverGoes c) : c.holds b.trace n ↔ (always (eventually c)).holds b.trace n := by
  rw [← eventually_settled b h n goes, holds_eventually]
  exact ⟨fun x => ⟨n, Nat.le_refl n, x⟩, fun ⟨_, le, x⟩ => was_true b h comes le x⟩

end Formula

/-- `Settled g f f'`: the steady formula f' can take the place of f. -/
inductive Settled (g : Graph) : Formula → Formula → Prop where
  | steady : f.steady → Settled g f f
  | condition : c.plain → g.NeverComes c → g.NeverGoes c → Settled g c (.mkAlways (.mkEventually c))
  | always : c.plain → g.NeverComes c → Settled g (.always c) (.mkEventually (.always c))
  | eventually : c.plain → g.NeverGoes c → Settled g (.eventually c) (.mkAlways (.eventually c))
  | not : Settled g a a' → Settled g (.not a) (.mkNot a')
  | and (as : List (Formula × Formula)) : (∀ a ∈ as, Settled g a.1 a.2) → Settled g (.and (as.map (·.1))) (.mkAnd (as.map (·.2)))
  | or (as : List (Formula × Formula)) : (∀ a ∈ as, Settled g a.1 a.2) → Settled g (.or (as.map (·.1))) (.mkOr (as.map (·.2)))

theorem Settled.same {g : Graph} (b : Behavior g) (h : Settled g f f') (n) : f'.holds b.trace n ↔ f.holds b.trace n := by
  induction h with
  | steady => exact Iff.rfl
  | condition h comes goes => rw [Formula.settled b h n comes goes]; simp
  | always h never => rw [Formula.always_settled b h n never]; simp
  | eventually h never => rw [Formula.eventually_settled b h n never]; simp
  | not _ ih => simp [ih]
  | and as _ ih =>
    rw [Formula.holds_mkAnd, Formula.holds_and]
    simp only [List.forall_mem_map]; exact forall₂_congr ih
  | or as _ ih =>
    rw [Formula.holds_mkOr, Formula.holds_or]
    exact (Formula.exists_map ih).trans (Formula.exists_map fun _ _ => Iff.rfl).symm

end Goint
