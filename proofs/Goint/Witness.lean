/-!
# The proof that there is no witness

This is the section "The proof that there is no such path" of docs/temporal.md, with Theorem 2. It speaks of any steps with marks, and not of formulas.
-/

namespace Goint

variable {Node Mark : Type}

/-- A step from one node to another, and the marks that it has. -/
structure Step (Node Mark : Type) where
  src : Node
  dst : Node
  marks : Mark → Prop

/-- An infinite path that uses only steps in E. -/
structure Path (E : Step Node Mark → Prop) where
  step : Nat → Step Node Mark
  inside : ∀ n, E (step n)
  next : ∀ n, (step n).dst = (step (n + 1)).src

/-- The mark i occurs infinitely often. -/
def Path.Often {E : Step Node Mark → Prop} (p : Path E) (i : Mark) : Prop := ∀ n, ∃ m, n ≤ m ∧ (p.step m).marks i

/-- A formula made of marks, with `not` only in front of them. `mark i false` is `not(i)`. -/
inductive Demand (Mark : Type) where
  | mark (i : Mark) (value : Bool)
  | and (ds : List (Demand Mark))
  | or (ds : List (Demand Mark))

namespace Demand

@[elab_as_elim]
theorem ind {motive : Demand Mark → Prop} (mark : ∀ i v, motive (mark i v)) (and : ∀ ds, (∀ d ∈ ds, motive d) → motive (and ds))
    (or : ∀ ds, (∀ d ∈ ds, motive d) → motive (or ds)) (d : Demand Mark) : motive d :=
  match d with
  | .mark i v => mark i v
  | .and ds => and ds fun d _ => ind mark and or d
  | .or ds => or ds fun d _ => ind mark and or d

/-- The value of a demand, if `often` has the marks that occur infinitely often. -/
def holds (often : Mark → Prop) : Demand Mark → Prop
  | mark i v => often i ↔ v = true
  | and ds => ∀ d ∈ ds, d.holds often
  | or ds => ∃ d, ∃ _ : d ∈ ds, d.holds often
termination_by d => d

section
variable (often : Mark → Prop)
@[simp] theorem holds_mark : (mark i v).holds often ↔ (often i ↔ v = true) := by rw [holds]
@[simp] theorem holds_and : (and ds).holds often ↔ ∀ d ∈ ds, d.holds often := by rw [holds]
@[simp] theorem holds_or : (or ds).holds often ↔ ∃ d ∈ ds, d.holds often := by simp [holds]
end

/-- The marks in a demand. -/
def marks : Demand Mark → List Mark
  | mark i _ => [i]
  | and ds => ds.flatMap fun d => d.marks
  | or ds => ds.flatMap fun d => d.marks

/-- Only the marks in a demand matter for its value. -/
theorem holds_same {often often' : Mark → Prop} (d : Demand Mark) (h : ∀ i ∈ d.marks, (often i ↔ often' i)) : d.holds often ↔ d.holds often' := by
  induction d using ind with
  | mark i v => simp [h i (by simp [marks])]
  | and ds ih =>
    simp only [marks, List.mem_flatMap] at h
    simp only [holds_and]; exact forall₂_congr fun d hd => ih d hd fun i hi => h i ⟨d, hd, hi⟩
  | or ds ih =>
    simp only [marks, List.mem_flatMap] at h
    simp only [holds_or]; exact exists_congr fun d => and_congr_right fun hd => ih d hd fun i hi => h i ⟨d, hd, hi⟩

/-- The demands that a demand is: `a and b` is the same as the two demands a and b. -/
def split : Demand Mark → List (Demand Mark)
  | and ds => ds.flatMap fun d => d.split
  | d => [d]

end Demand

/-- A condition is a list of demands, all of which should be true. A note has the same form. -/
abbrev Condition (Mark : Type) := List (Demand Mark)

def Condition.Met (φ : Condition Mark) (often : Mark → Prop) : Prop := ∀ d ∈ φ, d.holds often

/-- A path matters for a condition if there is no note of which all demands are true for it. -/
def Condition.Matters (notes : List (Condition Mark)) (often : Mark → Prop) : Prop := ∀ note ∈ notes, ¬ note.Met often

theorem met_split (d : Demand Mark) (often) : Condition.Met d.split often ↔ d.holds often := by
  induction d using Demand.ind with
  | and ds ih =>
    rw [Demand.split, Demand.holds_and]
    simp only [Condition.Met, List.mem_flatMap, forall_exists_index, and_imp]
    exact ⟨fun h d hd => (ih d hd).1 fun x hx => h x d hd hx, fun h x d hd hx => (ih d hd).2 (h d hd) x hx⟩
  | _ => simp [Demand.split, Condition.Met]

/-- `Known E φ i v`: the mark i has the value v because φ has this demand, or because of the marks of the steps in E. If neither is so, its value is unknown. -/
inductive Known (E : Step Node Mark → Prop) (φ : Condition Mark) (i : Mark) : Bool → Prop where
  | demand : .mark i v ∈ φ → Known E φ i v
  | none : (∀ s, E s → ¬ s.marks i) → Known E φ i false
  | all : (∀ s, E s → s.marks i) → Known E φ i true

/-- The demand is false with these values, whatever the unknown ones are. -/
inductive IsFalse (E : Step Node Mark → Prop) (φ : Condition Mark) : Demand Mark → Prop where
  | mark : Known E φ i (!v) → IsFalse E φ (.mark i v)
  | and : d ∈ ds → IsFalse E φ d → IsFalse E φ (.and ds)
  | or : (∀ d ∈ ds, IsFalse E φ d) → IsFalse E φ (.or ds)

/-- E rules out φ: a mark gets both values, or a demand is false. -/
def RulesOut (E : Step Node Mark → Prop) (φ : Condition Mark) : Prop := (∃ i, Known E φ i true ∧ Known E φ i false) ∨ ∃ d ∈ φ, IsFalse E φ d

/-- `Shown E φ notes`: the rules show that E has no witness for φ that matters. -/
inductive Shown : (Step Node Mark → Prop) → Condition Mark → List (Condition Mark) → Prop where
  | marks : RulesOut E φ → Shown E φ notes
  | elsewhere : note ∈ notes → (∀ d ∈ note, d ∈ φ) → Shown E φ notes
  | order (number : Node → Nat) : (∀ s, E s → number s.dst ≤ number s.src) →
      (∀ n, (∃ s, E s ∧ number s.src = n ∧ number s.dst = n) → Shown (fun s => E s ∧ number s.src = n ∧ number s.dst = n) φ notes) → Shown E φ notes
  /-- H may also be empty. Then this rule changes nothing. -/
  | avoid (H : List Mark) : (∀ i ∈ H, RulesOut E (.mark i true :: φ)) →
      Shown (fun s => E s ∧ ∀ i ∈ H, ¬ s.marks i) φ notes → Shown E φ notes
  /-- φ has the demand `.or ds`, and `rest` has the others. Each part d of it takes its place once, with a note for each part before d. -/
  | choose : (∀ d, d ∈ φ ↔ d = .or ds ∨ d ∈ rest) →
      (∀ before d after, ds = before ++ d :: after → Shown E (d.split ++ rest) (notes ++ before.map Demand.split)) → Shown E φ notes

/-- A path that meets the condition has no value other than those that are known. -/
theorem known_right {E : Step Node Mark → Prop} (p : Path E) (h : Condition.Met φ p.Often) (k : Known E φ i v) : p.Often i ↔ v = true := by
  cases k with
  | demand k => simpa using h _ k
  | none k => simp only [Bool.false_eq_true, iff_false]; exact fun x => let ⟨m, _, x⟩ := x 0; k _ (p.inside m) x
  | all k => simp only [iff_true]; exact fun n => ⟨n, Nat.le_refl n, k _ (p.inside n)⟩

theorem false_right {E : Step Node Mark → Prop} (p : Path E) (h : Condition.Met φ p.Often) (f : IsFalse E φ d) : ¬ d.holds p.Often := by
  induction f with
  | mark k => rw [Demand.holds_mark, known_right p h k]; simp
  | and hd _ ih => rw [Demand.holds_and]; exact fun x => ih (x _ hd)
  | or _ ih => rw [Demand.holds_or]; exact fun ⟨d, hd, x⟩ => ih d hd x

theorem not_ruledOut {E : Step Node Mark → Prop} (p : Path E) (h : Condition.Met φ p.Often) : ¬ RulesOut E φ
  | .inl ⟨_, t, f⟩ => by simpa using (known_right p h f).1 ((known_right p h t).2 rfl)
  | .inr ⟨d, hd, f⟩ => false_right p h f (h d hd)

/-- The rest of a path, as a path that uses only steps in F. -/
def Path.drop {E F : Step Node Mark → Prop} (p : Path E) (k : Nat) (h : ∀ n, F (p.step (k + n))) : Path F :=
  ⟨fun n => p.step (k + n), h, fun n => p.next (k + n)⟩

theorem Path.often_drop {E F : Step Node Mark → Prop} (p : Path E) (k) (h : ∀ n, F (p.step (k + n))) : (p.drop k h).Often = p.Often := by
  funext i; apply propext; constructor
  · intro x n; obtain ⟨m, hm, x⟩ := x n; exact ⟨k + m, by omega, x⟩
  · intro x n; obtain ⟨m, hm, x⟩ := x (k + n)
    exact ⟨m - k, by omega, by show (p.step (k + (m - k))).marks i; rwa [show k + (m - k) = m by omega]⟩

/-- Numbers that never go up stay the same from some place on. -/
theorem settles (f : Nat → Nat) (h : ∀ n, f (n + 1) ≤ f n) : ∃ k, ∀ n, f (k + n) = f k := by
  have mono : ∀ k n, f (k + n) ≤ f k := by
    intro k n; induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans (h _) ih
  suffices ∀ b k, f k ≤ b → ∃ k, ∀ n, f (k + n) = f k from this (f 0) 0 (Nat.le_refl _)
  intro b; induction b with
  | zero => intro k hk; exact ⟨k, fun n => by have := mono k n; omega⟩
  | succ b ih =>
    intro k hk
    by_cases c : ∃ n, f (k + n) < f k
    · obtain ⟨n, hn⟩ := c; exact ih (k + n) (by omega)
    · exact ⟨k, fun n => by have := mono k n; have : ¬ f (k + n) < f k := fun x => c ⟨n, x⟩; omega⟩

/-- Finitely many marks that do not occur infinitely often do not occur at all from some place on. -/
theorem ends {E : Step Node Mark → Prop} (p : Path E) (H : List Mark) (h : ∀ i ∈ H, ¬ p.Often i) : ∃ k, ∀ n, ∀ i ∈ H, ¬ (p.step (k + n)).marks i := by
  induction H with
  | nil => exact ⟨0, fun _ _ h => by simp at h⟩
  | cons j H ih =>
    obtain ⟨k, hk⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have := h j List.mem_cons_self
    simp only [Path.Often, Classical.not_forall, not_exists, not_and] at this
    obtain ⟨l, hl⟩ := this
    refine ⟨k + l, fun n i hi => ?_⟩
    cases List.mem_cons.1 hi with
    | inl e => exact e ▸ hl _ (by omega)
    | inr m => have := hk (l + n) i m; rwa [show k + (l + n) = k + l + n by omega] at this

/-- The first element of a list with some property. -/
theorem first {p : α → Prop} {l : List α} (h : ∃ a ∈ l, p a) : ∃ before a after, l = before ++ a :: after ∧ p a ∧ ∀ b ∈ before, ¬ p b := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : p b
    · exact ⟨[], b, l, rfl, hb, by simp⟩
    · obtain ⟨before, a, after, e, ha, no⟩ := ih (by simpa [hb] using h)
      exact ⟨b :: before, a, after, by simp [e], ha, by simpa [hb] using no⟩

/-! Each rule is right: if there is no witness in the cases that it leaves, there is none. -/

/-- E has no witness for φ that matters. -/
def NoWitness (E : Step Node Mark → Prop) (φ : Condition Mark) (notes : List (Condition Mark)) : Prop :=
  ∀ p : Path E, φ.Met p.Often → ¬ Condition.Matters notes p.Often

theorem NoWitness.marks {E : Step Node Mark → Prop} (h : RulesOut E φ) : NoWitness E φ notes := fun p hφ _ => not_ruledOut p hφ h

theorem NoWitness.elsewhere {E : Step Node Mark → Prop} (h : note ∈ notes) (sub : ∀ often, φ.Met often → note.Met often) : NoWitness E φ notes :=
  fun _ hφ hm => hm _ h (sub _ hφ)

theorem NoWitness.order {E : Step Node Mark → Prop} (number : Node → Nat) (down : ∀ s, E s → number s.dst ≤ number s.src)
    (left : ∀ n, (∃ s, E s ∧ number s.src = n ∧ number s.dst = n) → NoWitness (fun s => E s ∧ number s.src = n ∧ number s.dst = n) φ notes) :
    NoWitness E φ notes := by
  intro p hφ hm
  obtain ⟨k, hk⟩ := settles (fun n => number (p.step n).src) fun n => by
    have := down _ (p.inside n); rwa [p.next n] at this
  have hs : ∀ n, E (p.step (k + n)) ∧ number (p.step (k + n)).src = number (p.step k).src ∧ number (p.step (k + n)).dst = number (p.step k).src :=
    fun n => ⟨p.inside _, hk n, by rw [p.next]; exact hk (n + 1)⟩
  have e := p.often_drop (F := fun s => E s ∧ number s.src = number (p.step k).src ∧ number s.dst = number (p.step k).src) k hs
  exact left _ ⟨_, hs 0⟩ (p.drop k hs) (e ▸ hφ) (e ▸ hm)

theorem NoWitness.avoid {E : Step Node Mark → Prop} (H : List Mark) (out : ∀ i ∈ H, RulesOut E (.mark i true :: φ))
    (left : NoWitness (fun s => E s ∧ ∀ i ∈ H, ¬ s.marks i) φ notes) : NoWitness E φ notes := by
  intro p hφ hm
  obtain ⟨k, hk⟩ := ends p H fun i hi c => not_ruledOut p (φ := .mark i true :: φ) (fun d hd => by
    cases List.mem_cons.1 hd with
    | inl e => simpa [e] using c
    | inr m => exact hφ d m) (out i hi)
  have hs : ∀ n, E (p.step (k + n)) ∧ ∀ i ∈ H, ¬ (p.step (k + n)).marks i := fun n => ⟨p.inside _, hk n⟩
  have e := p.often_drop (F := fun s => E s ∧ ∀ i ∈ H, ¬ s.marks i) k hs
  exact left (p.drop k hs) (e ▸ hφ) (e ▸ hm)

/-- For the rule "choose": `new a` is φ with the part a in place of an `or`, and `part a` is a itself. -/
theorem NoWitness.choose {E : Step Node Mark → Prop} {parts : List α} {new part : α → Condition Mark}
    (some : ∀ often, φ.Met often → ∃ a ∈ parts, (part a).Met often) (right : ∀ a often, φ.Met often → (part a).Met often → (new a).Met often)
    (left : ∀ before a after, parts = before ++ a :: after → NoWitness E (new a) (notes ++ before.map part)) : NoWitness E φ notes := by
  intro p hφ hm
  obtain ⟨before, a, after, e, ha, no⟩ := first (some _ hφ)
  refine left before a after e p (right a _ hφ ha) fun note hnote => ?_
  cases List.mem_append.1 hnote with
  | inl x => exact hm note x
  | inr x => obtain ⟨b, hb, rfl⟩ := List.mem_map.1 x; exact no b hb

/-- **Theorem 2.** If the rules show that E has no witness for φ that matters, then this is so. -/
theorem no_witness {E : Step Node Mark → Prop} {φ : Condition Mark} {notes} (h : Shown E φ notes) : NoWitness E φ notes := by
  induction h with
  | marks h => exact .marks h
  | elsewhere hN sub => exact .elsewhere hN fun _ hφ d hd => hφ d (sub d hd)
  | order number down _ ih => exact .order number down ih
  | avoid H out _ ih => exact .avoid H out ih
  | @choose φ ds rest E notes mem _ ih =>
    refine .choose (part := Demand.split) (fun often hφ => by simpa [met_split] using hφ _ ((mem _).2 (.inl rfl))) (fun d often hφ hd x hx => ?_) ih
    exact (List.mem_append.1 hx).elim (hd x) fun hx => hφ x ((mem x).2 (.inr hx))

/-- **Theorem 2** for no notes: there is no witness at all. -/
theorem no_witness_at_all {E : Step Node Mark → Prop} {φ : Condition Mark} (h : Shown E φ []) (p : Path E) : ¬ φ.Met p.Often :=
  fun hφ => no_witness h p hφ (by simp [Condition.Matters])

end Goint
