import Goint.Witness

/-!
# There is always an answer

This is Theorem 3 of docs/temporal.md: for finitely many steps, there is a loop that is a witness, or the rules show that there is none. The proof is not quite that of the document: as long as some node does not reach another one, it cuts the steps in two, and does not need the components.
-/

namespace Goint

open Classical

variable {Node Mark : Type}

/-! ## Walks and loops -/

/-- `Walk E u l v`: the steps in the list l lead from u to v, and are in E. -/
inductive Walk (E : Step Node Mark → Prop) : Node → List (Step Node Mark) → Node → Prop where
  | nil : Walk E u [] u
  | cons : E s → Walk E s.dst l v → Walk E s.src (s :: l) v

theorem Walk.append {E : Step Node Mark → Prop} (h : Walk E u l v) (h' : Walk E v l' w) : Walk E u (l ++ l') w := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem Walk.inside {E : Step Node Mark → Prop} (h : Walk E u l v) : ∀ s ∈ l, E s := by
  induction h with
  | nil => simp
  | cons hs _ ih => simpa using ⟨hs, ih⟩

theorem Walk.next {E : Step Node Mark → Prop} (h : Walk E u l v) (n) (hn : n < l.length) : l[n].dst = if h : n + 1 < l.length then l[n + 1].src else v := by
  induction h generalizing n with
  | nil => simp at hn
  | @cons s _ _ _ hw ih =>
    cases n with
    | zero => rw [List.getElem_cons_zero]; generalize s.dst = w at hw; cases hw <;> simp
    | succ n => simpa using ih n (by simpa using hn)

/-- A path that repeats the same steps forever, from some place on. -/
def Path.IsLoop {E : Step Node Mark → Prop} (p : Path E) : Prop := ∃ start length, 0 < length ∧ ∀ n, start ≤ n → p.step (n + length) = p.step n

/-- A walk back to its first node gives a path that repeats it forever, and has the marks of its steps infinitely often. -/
theorem Walk.loop {E : Step Node Mark → Prop} (h : Walk E u l u) (hl : 0 < l.length) :
    ∃ p : Path E, p.IsLoop ∧ ∀ i, p.Often i ↔ ∃ s ∈ l, s.marks i := by
  have lt : ∀ n, n % l.length < l.length := fun n => Nat.mod_lt n hl
  have next : ∀ n, (l[n % l.length]'(lt n)).dst = (l[(n + 1) % l.length]'(lt (n + 1))).src := by
    intro n
    have e : (n + 1) % l.length = (n % l.length + 1) % l.length := (Nat.mod_add_mod _ _ _).symm
    simp only [h.next _ (lt n), e]; split
    · next c => simp only [Nat.mod_eq_of_lt c]
    · next c =>
      have : n % l.length + 1 = l.length := by have := lt n; omega
      simp only [this, Nat.mod_self]; cases h <;> simp at hl ⊢
  refine ⟨⟨fun n => l[n % l.length]'(lt n), fun n => h.inside _ (List.getElem_mem _), next⟩, ⟨0, l.length, hl, fun n _ => by simp⟩, fun i => ⟨?_, ?_⟩⟩
  · intro x; obtain ⟨m, _, x⟩ := x 0; exact ⟨_, List.getElem_mem _, x⟩
  · rintro ⟨s, hs, x⟩ n
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    refine ⟨n * l.length + k, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_right n hl; omega
    · show (l[(n * l.length + k) % l.length]'(lt _)).marks i
      simpa only [Nat.mul_add_mod_of_lt hk] using x

/-! ## One loop with all steps -/

/-- There is a walk from u to v. -/
def Reaches (E : Step Node Mark → Prop) (u v : Node) : Prop := ∃ l, Walk E u l v

theorem Reaches.refl {E : Step Node Mark → Prop} (u) : Reaches E u u := ⟨[], .nil⟩
theorem Reaches.trans {E : Step Node Mark → Prop} : Reaches E u v → Reaches E v w → Reaches E u w := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.append h'⟩
theorem Reaches.step {E : Step Node Mark → Prop} (h : E s) : Reaches E s.src s.dst := ⟨[s], .cons h .nil⟩

/-- All nodes from which one of the steps leads, or to which one leads. -/
def nodesIn (steps : List (Step Node Mark)) : List Node := steps.map (·.src) ++ steps.map (·.dst)

theorem src_mem {steps : List (Step Node Mark)} (h : s ∈ steps) : s.src ∈ nodesIn steps := List.mem_append_left _ (List.mem_map_of_mem h)
theorem dst_mem {steps : List (Step Node Mark)} (h : s ∈ steps) : s.dst ∈ nodesIn steps := List.mem_append_right _ (List.mem_map_of_mem h)

/-- If every two nodes of some steps reach each other, one walk back to its first node has all of the steps. -/
theorem exists_round {steps : List (Step Node Mark)} (h : steps ≠ []) (reach : ∀ u ∈ nodesIn steps, ∀ v ∈ nodesIn steps, Reaches (· ∈ steps) u v) :
    ∃ u l, Walk (· ∈ steps) u l u ∧ 0 < l.length ∧ ∀ s ∈ steps, s ∈ l := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
  -- A walk with some of the steps, back to the source of s.
  have some : ∀ part : List (Step Node Mark), (∀ t ∈ part, t ∈ steps) → ∃ l, Walk (· ∈ steps) s.src l s.src ∧ ∀ t ∈ part, t ∈ l := by
    intro part; induction part with
    | nil => exact fun _ => ⟨[], .nil, by simp⟩
    | cons t part ih =>
      intro sub
      obtain ⟨l, hl, all⟩ := ih fun t ht => sub t (List.mem_cons_of_mem _ ht)
      have ht := sub t List.mem_cons_self
      obtain ⟨there, a⟩ := reach _ (src_mem hs) _ (src_mem ht)
      obtain ⟨back, b⟩ := reach _ (dst_mem ht) _ (src_mem hs)
      refine ⟨there ++ t :: back ++ l, (a.append (.cons ht b)).append hl, fun x hx => ?_⟩
      cases List.mem_cons.1 hx with
      | inl e => simp [e]
      | inr m => simp [all x m]
  obtain ⟨l, hl, all⟩ := some steps fun _ h => h
  exact ⟨s.src, l, hl, List.length_pos_of_mem (all s hs), all⟩

/-! ## Theorem 3 -/

/-- How many `or` a demand has. -/
def Demand.ors : Demand Mark → Nat
  | mark _ _ => 0
  | and ds => (ds.map fun d => d.ors).sum
  | or ds => 1 + (ds.map fun d => d.ors).sum

def Condition.ors (φ : Condition Mark) : Nat := (φ.map Demand.ors).sum

theorem split_ors (d : Demand Mark) : Condition.ors d.split = d.ors := by
  induction d using Demand.ind with
  | and ds ih =>
    rw [Demand.split, Demand.ors]
    induction ds with
    | nil => rfl
    | cons d ds ih' => simp_all [Condition.ors]
  | _ => simp [Demand.split, Condition.ors]

/-- No demand is an `and`. If one were, its parts could take its place. -/
def Condition.Flat (φ : Condition Mark) : Prop := ∀ ds, .and ds ∉ φ

theorem split_flat (d : Demand Mark) : Condition.Flat d.split := by
  induction d using Demand.ind with
  | and ds ih => intro x hx; rw [Demand.split] at hx; obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx; exact ih d hd x hx
  | _ => simp [Condition.Flat, Demand.split]

/-- There is a loop that is a witness. -/
def Found (E : Step Node Mark → Prop) (φ : Condition Mark) : Prop := ∃ p : Path E, p.IsLoop ∧ φ.Met p.Often

theorem Found.mono {E F : Step Node Mark → Prop} (sub : ∀ s, E s → F s) : Found E φ → Found F φ :=
  fun ⟨p, loop, met⟩ => ⟨⟨p.step, fun n => sub _ (p.inside n), p.next⟩, loop, met⟩

/-- **Theorem 3** for a condition without `and`. The induction is first on the number of steps, and then on the number of `or`. -/
theorem loop_or_shown (steps : List (Step Node Mark)) (φ : Condition Mark) (notes) (flat : φ.Flat) : Found (· ∈ steps) φ ∨ Shown (· ∈ steps) φ notes := by
  -- The induction for fewer steps: only those with P.
  have part : ∀ P : Step Node Mark → Prop, (∃ s ∈ steps, ¬ P s) → Found (· ∈ steps) φ ∨ Shown (fun s => s ∈ steps ∧ P s) φ notes := by
    intro P h
    have fewer : (steps.filter fun s => decide (P s)).length < steps.length := List.length_filter_lt_length_iff_exists.2 (by simpa using h)
    exact .imp (.mono fun _ h => (List.mem_filter.1 h).1) (fun h => by simpa using h) (loop_or_shown (steps.filter fun s => decide (P s)) φ notes flat)
  by_cases reach : ∀ u ∈ nodesIn steps, ∀ v ∈ nodesIn steps, Reaches (· ∈ steps) u v
  case neg =>
    -- Some u does not reach some v. The nodes that u reaches get the number 0, and all others 1.
    simp only [Classical.not_forall] at reach
    obtain ⟨u, hu, v, hv, no⟩ := reach
    let number := fun w => if Reaches (· ∈ steps) u w then 0 else 1
    have down : ∀ s ∈ steps, number s.dst ≤ number s.src := by
      intro s hs; have : Reaches (· ∈ steps) u s.src → Reaches (· ∈ steps) u s.dst := fun h => h.trans (.step hs)
      simp only [number]; split <;> split <;> simp_all
    by_cases found : Found (· ∈ steps) φ
    · exact .inl found
    refine .inr (.order number down fun n _ => (part _ ?_).resolve_left found)
    obtain ⟨w, hw, h⟩ : ∃ w ∈ nodesIn steps, number w ≠ n := by
      by_cases e : n = 0
      · exact ⟨v, hv, by simp [number, no, e]⟩
      · exact ⟨u, hu, by simp [number, Reaches.refl, Ne.symm e]⟩
    rcases List.mem_append.1 hw with m | m <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m <;> exact ⟨s, hs, by simp [h]⟩
  case pos =>
  by_cases empty : steps = []
  · exact .inr (.order (fun _ => 0) (by simp) (by simp [empty]))
  -- One loop has all steps.
  obtain ⟨u, l, walk, pos, all⟩ := exists_round empty reach
  obtain ⟨p, loop, often⟩ := walk.loop pos
  have often : ∀ i, p.Often i ↔ ∃ s ∈ steps, s.marks i := fun i =>
    (often i).trans ⟨fun ⟨s, hs, x⟩ => ⟨s, walk.inside s hs, x⟩, fun ⟨s, hs, x⟩ => ⟨s, all s hs, x⟩⟩
  by_cases met : φ.Met p.Often
  · exact .inl ⟨p, loop, met⟩
  -- Some demand is false for it.
  simp only [Condition.Met, Classical.not_forall] at met
  obtain ⟨d, hd, no⟩ := met
  match d with
  | .and ds => exact absurd hd (flat ds)
  | .mark i true => exact .inr (.marks (.inl ⟨i, .demand hd, .none (by simpa [often] using no)⟩))
  | .mark i false =>
    refine (part _ (by simpa [often] using no)).imp_right (.avoid [i] fun j hj => ?_)
    rw [List.mem_singleton.1 hj]
    exact .inl ⟨i, .demand List.mem_cons_self, .demand (List.mem_cons_of_mem _ hd)⟩
  | .or ds =>
    obtain ⟨φ₁, φ₂, rfl⟩ := List.append_of_mem hd
    by_cases found : Found (· ∈ steps) (φ₁ ++ .or ds :: φ₂)
    · exact .inl found
    refine .inr (.choose (ds := ds) (rest := φ₁ ++ φ₂) (by simp [or_left_comm]) fun before d after e => ?_)
    have fewer : Condition.ors (d.split ++ (φ₁ ++ φ₂)) < Condition.ors (φ₁ ++ .or ds :: φ₂) := by
      have := split_ors d
      simp only [Condition.ors, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Demand.ors, e] at *; omega
    refine (loop_or_shown steps _ _ fun x hx => ?_).resolve_left fun ⟨q, loop, met⟩ => found ⟨q, loop, fun x hx => ?_⟩
    · have := flat x; have := split_flat d x; simp_all
    · by_cases e' : x = .or ds
      · rw [e', Demand.holds_or]; exact ⟨d, by simp [e], (met_split d _).1 fun y hy => met y (List.mem_append_left _ hy)⟩
      · exact met x (by simp_all)
termination_by (steps.length, φ.ors)

/-- **Theorem 3.** For finitely many steps and any condition, there is a witness that is a loop, or the rules show that there is none. The demands are split first, so that none is an `and`. -/
theorem always_an_answer (steps : List (Step Node Mark)) (φ : Condition Mark) : Found (· ∈ steps) φ ∨ Shown (· ∈ steps) (φ.flatMap Demand.split) [] := by
  refine (loop_or_shown steps _ [] fun ds h => ?_).imp_left fun ⟨p, loop, met⟩ => ⟨p, loop, fun d hd => (met_split d _).1 fun x hx => met x (List.mem_flatMap.2 ⟨d, hd, hx⟩)⟩
  obtain ⟨d, _, h⟩ := List.mem_flatMap.1 h; exact split_flat d ds h

end Goint
