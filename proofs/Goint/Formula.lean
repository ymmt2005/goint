/-!
# Formulas, and what they mean

This is the section "Formulas" of docs/temporal.md, and Lemma 1. The table there writes the other operators with the ones here.
-/

namespace Goint

/-- A formula is true or false at each place of a behavior. A condition is about the step from there, and has a number.
`and []` is true, and `or []` is false. -/
inductive Formula where
  | cond (number : Nat)
  | not (a : Formula)
  | and (as : List Formula)
  | or (as : List Formula)
  | always (a : Formula)
  | eventually (a : Formula)

namespace Formula

/-- Induction for formulas. The rule that Lean makes by itself has a case for lists, too. -/
@[elab_as_elim]
theorem ind {motive : Formula → Prop} (cond : ∀ c, motive (cond c)) (not : ∀ a, motive a → motive (not a))
    (and : ∀ as, (∀ a ∈ as, motive a) → motive (and as)) (or : ∀ as, (∀ a ∈ as, motive a) → motive (or as))
    (always : ∀ a, motive a → motive (always a)) (eventually : ∀ a, motive a → motive (eventually a)) (f : Formula) : motive f :=
  match f with
  | .cond c => cond c
  | .not a => not a (ind cond not and or always eventually a)
  | .and as => and as fun a _ => ind cond not and or always eventually a
  | .or as => or as fun a _ => ind cond not and or always eventually a
  | .always a => always a (ind cond not and or always eventually a)
  | .eventually a => eventually a (ind cond not and or always eventually a)

mutual
/-- The formulas are written in the same way. -/
def same : Formula → Formula → Bool
  | cond c, cond d => c == d
  | not a, not b | always a, always b | eventually a, eventually b => same a b
  | and as, and bs | or as, or bs => sames as bs
  | _, _ => false

def sames : List Formula → List Formula → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sames as bs
  | _, _ => false
end

theorem same_iff (f g : Formula) : same f g ↔ f = g := by
  induction f using Formula.rec (motive_2 := fun as => ∀ bs, sames as bs ↔ as = bs) generalizing g with
  | nil | cons => rename_i bs; cases bs <;> simp_all [sames]
  | _ => cases g <;> simp_all [same]

instance : DecidableEq Formula := fun f g => decidable_of_iff _ (same_iff f g)

/-- `f.holds w n` says that f is true at the place n of a behavior. `w n c` says that the condition c is true for the step from the place n. -/
def holds (w : Nat → Nat → Prop) : Formula → Nat → Prop
  | cond c, n => w n c
  | not a, n => ¬ a.holds w n
  | and as, n => ∀ a ∈ as, a.holds w n
  | or as, n => ∃ a, ∃ _ : a ∈ as, a.holds w n
  | always a, n => ∀ m, n ≤ m → a.holds w m
  | eventually a, n => ∃ m, n ≤ m ∧ a.holds w m
termination_by f => f

section
variable (w : Nat → Nat → Prop) (n : Nat)
@[simp] theorem holds_cond : (cond c).holds w n ↔ w n c := by rw [holds]
@[simp] theorem holds_not : (not a).holds w n ↔ ¬ a.holds w n := by rw [holds]
@[simp] theorem holds_and : (and as).holds w n ↔ ∀ a ∈ as, a.holds w n := by rw [holds]
@[simp] theorem holds_or : (or as).holds w n ↔ ∃ a ∈ as, a.holds w n := by simp [holds]
@[simp] theorem holds_always : (always a).holds w n ↔ ∀ m, n ≤ m → a.holds w m := by rw [holds]
@[simp] theorem holds_eventually : (eventually a).holds w n ↔ ∃ m, n ≤ m ∧ a.holds w m := by rw [holds]
end

/-- A steady formula is true at all places of a behavior or at none, see `steady_same`. -/
def steady : Formula → Bool
  | cond _ => false
  | not a => a.steady
  | and as => as.all fun a => a.steady
  | or as => as.all fun a => a.steady
  | always (eventually _) => true
  | eventually (always _) => true
  | always _ => false
  | eventually _ => false

@[simp] theorem steady_and : (and as).steady = as.all steady := by simp [steady]
@[simp] theorem steady_or : (or as).steady = as.all steady := by simp [steady]

theorem infinitely_same (a : Formula) (w n m) : (always (eventually a)).holds w n → (always (eventually a)).holds w m := by
  simp only [holds_always, holds_eventually]
  intro h k _
  obtain ⟨j, hj, ha⟩ := h (max n k) (Nat.le_max_left ..)
  exact ⟨j, by omega, ha⟩

theorem finallyAlways_same (a : Formula) (w n m) : (eventually (always a)).holds w n → (eventually (always a)).holds w m := by
  simp only [holds_always, holds_eventually]
  intro ⟨j, _, ha⟩
  exact ⟨max m j, by omega, fun k hk => ha k (by omega)⟩

/-- **Lemma 1.** In every behavior, a steady formula is true at all places or at none. -/
theorem steady_same {f : Formula} (h : f.steady) (w n m) : f.holds w n ↔ f.holds w m := by
  induction f using ind with
  | cond => simp [steady] at h
  | not a ih => simp [ih (by simpa [steady] using h)]
  | and as ih =>
    simp only [steady_and, List.all_eq_true] at h
    simp only [holds_and]
    exact forall₂_congr fun a ha => ih a ha (h a ha)
  | or as ih =>
    simp only [steady_or, List.all_eq_true] at h
    simp only [holds_or]
    exact exists_congr fun a => and_congr_right fun ha => ih a ha (h a ha)
  | always a =>
    cases a <;> simp [steady] at h
    exact ⟨infinitely_same _ w n m, infinitely_same _ w m n⟩
  | eventually a =>
    cases a <;> simp [steady] at h
    exact ⟨finallyAlways_same _ w n m, finallyAlways_same _ w m n⟩

end Formula
end Goint
