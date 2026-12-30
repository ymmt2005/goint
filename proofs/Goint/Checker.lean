import Goint.Nodes

/-!
# What the checker accepts

This is the section "The checks" of docs/temporal.md, with Theorem 4.
-/

namespace Goint

open Formula

/-- The problem is done without nodes: a formula cannot have its value, or should have both, or the problem has all formulas of a note. -/
def Done (p : Problem) (notes : List Problem) : Prop :=
  (∃ v, (const v, !v) ∈ p) ∨ (∃ f, (f, true) ∈ p ∧ (f, false) ∈ p) ∨ ∃ note ∈ notes, ∀ x ∈ note, x ∈ p

/-- The parts of a formula, one of which must have the value: the cases of the rule "either". -/
def cases : Want → Option (List Formula)
  | (.or as, true) | (.and as, false) => some as
  | (.eventually (.or as), true) => some (as.map mkEventually)
  | (.always (.and as), false) => some (as.map mkAlways)
  | _ => none

/-- The numbers that a proof gives to the nodes. 0 stands for a node that has none. The points are those of the document. -/
structure Numbered (g : Graph) (p : Problem) where
  parts : Parts
  /-- Point 2: each formula has the bits that its value needs. -/
  enough : parts.Enough p
  number : Node g parts → Nat
  /-- Point 3: each start has a number. -/
  starts : ∀ x, Start g parts p x → number x ≠ 0
  /-- Point 4: each allowed step from a node with a number leads to one with a number that is not higher. -/
  steps : ∀ s, Allowed g parts s → number s.src ≠ 0 → number s.dst ≠ 0 ∧ number s.dst ≤ number s.src
  /-- Point 5: the steps between the nodes with one number have no witness for the condition. -/
  between : ∀ n, n ≠ 0 → Shown (fun s => Allowed g parts s ∧ number s.src = n ∧ number s.dst = n) (condition parts p) []

/-- `Accepted g p notes`: the checker accepts a proof that a problem has no solution that matters. The rules are those of point 1, and "nodes". -/
inductive Accepted (g : Graph) : Problem → List Problem → Prop where
  | never : Done p notes → Accepted g p notes
  /-- The rule "either". The problem has w, and `rest` has the others. -/
  | either : (∀ x, x ∈ p ↔ x = w ∨ x ∈ rest) → cases w = some parts →
      (∀ before a after, parts = before ++ a :: after → Accepted g (rest ++ split a w.2) (notes ++ before.map (split · w.2))) → Accepted g p notes
  /-- "Either", if the rest demands all that one of the parts does. -/
  | without : (∀ x, x ∈ p ↔ x = w ∨ x ∈ rest) → cases w = some parts → a ∈ parts → (∀ x ∈ split a w.2, x ∈ rest) →
      Accepted g rest notes → Accepted g p notes
  /-- The rule "steady". The document takes the largest steady formula directly below an operator, but any one is right. -/
  | steady : f.steady → (∀ v, Accepted g (flatten ((f, v) :: p.map fun x => (x.1.replace f v, x.2))) notes) → Accepted g p notes
  /-- The rule "settle". `to` has each formula with its value, and the one that takes its place. -/
  | settle (to : List (Want × Formula)) : (∀ x ∈ to, x.2 = x.1.1 ∨ Settled g x.1.1 x.2) →
      Accepted g (flatten (to.map fun x => (x.2, x.1.2))) notes → Accepted g (to.map (·.1)) notes
  | nodes : Numbered g p → Accepted g p notes

theorem not_solved_of_done {p : Problem} {notes w} (h : Done p notes) (s : p.Solved w) : ¬ Matters notes w := by
  rcases h with ⟨v, h⟩ | ⟨f, t, f'⟩ | ⟨note, hn, sub⟩
  · have := s _ h; cases v <;> simp [Want.holds] at this
  · have := s _ t; have := s _ f'; simp_all [Want.holds]
  · exact fun m => m note hn fun x hx => s x (sub x hx)

/-- If a formula has its value, so does one of its parts. -/
theorem cases_right {x : Want} {parts} (h : cases x = some parts) {w} (s : x.holds w) : ∃ a ∈ parts, a.holds w 0 ↔ x.2 = true := by
  unfold cases at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  · simpa [Want.holds] using s
  · simpa [Want.holds] using s
  · simp only [Want.holds, holds_eventually, holds_or, iff_true] at s
    obtain ⟨m, _, a, ha, x⟩ := s
    exact ⟨_, List.mem_map_of_mem ha, by simpa using ⟨m, x⟩⟩
  · simp only [Want.holds, holds_always, holds_and, Bool.false_eq_true, iff_false, Classical.not_forall] at s
    obtain ⟨m, _, a, ha, x⟩ := s
    exact ⟨_, List.mem_map_of_mem ha, by simpa using ⟨m, x⟩⟩

/-- A problem has no solution if there are numbers like this. -/
theorem no_solution {g : Graph} {p : Problem} (h : Numbered g p) (b : Behavior g) : ¬ p.Solved b.trace := by
  intro s
  obtain ⟨start, met⟩ := path_of_solution b h.enough s
  generalize b.path h.enough s = π at start met
  have numbered : ∀ n, h.number (π.step n).src ≠ 0 := by
    intro n; induction n with
    | zero => exact h.starts _ start
    | succ n ih => rw [← π.next n]; exact (h.steps _ (π.inside n) ih).1
  have shown : Shown (fun s => Allowed g h.parts s ∧ h.number s.src ≠ 0) (condition h.parts p) [] := by
    refine .order h.number (fun s hs => (h.steps s hs.1 hs.2).2) fun n ⟨s, hs, e, _⟩ => ?_
    have : (fun s => (Allowed g h.parts s ∧ h.number s.src ≠ 0) ∧ h.number s.src = n ∧ h.number s.dst = n) =
        fun s => Allowed g h.parts s ∧ h.number s.src = n ∧ h.number s.dst = n :=
      funext fun t => propext ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, x.2.1 ▸ e ▸ hs.2⟩, x.2⟩⟩
    exact this ▸ h.between n (e ▸ hs.2)
  exact no_witness_at_all shown ⟨π.step, fun n => ⟨π.inside n, numbered n⟩, π.next⟩ met

/-- If the checker accepts a proof for a problem, no behavior that matters solves it. -/
theorem accepted_right {g : Graph} (h : Accepted g p notes) (b : Behavior g) : p.Solved b.trace → ¬ Matters notes b.trace := by
  induction h with
  | never h => exact not_solved_of_done h
  | @either p w rest parts notes mem hc _ ih =>
    intro s m
    obtain ⟨before, a, after, e, ha, no⟩ := first (cases_right hc (s w ((mem w).2 (.inl rfl))))
    refine ih before a after e (solved_append.2 ⟨fun x hx => s x ((mem x).2 (.inr hx)), (solved_split a w.2 _).2 ha⟩) fun note hn => ?_
    cases List.mem_append.1 hn with
    | inl hn => exact m note hn
    | inr hn =>
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hn
      exact fun x => no a' ha' ((solved_split a' w.2 _).1 x)
  | without mem _ _ _ _ ih => exact fun s => ih fun x hx => s x ((mem x).2 (.inr hx))
  | @steady f notes p hf _ ih =>
    intro s
    -- The value of f in this behavior.
    obtain ⟨v, hv⟩ : ∃ v : Bool, f.holds b.trace 0 ↔ v = true := by
      by_cases x : f.holds b.trace 0
      · exact ⟨true, by simpa using x⟩
      · exact ⟨false, by simpa using x⟩
    refine ih v ((solved_flatten _ _).2 (solved_cons.2 ⟨hv, fun x hx => ?_⟩))
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (holds_replace (fun n => (steady_same hf _ n 0).trans hv) y.1 0).trans (s y hy)
  | @settle notes to same _ ih =>
    intro s
    refine ih ((solved_flatten _ _).2 fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hs : y.1.holds b.trace := s _ (List.mem_map_of_mem hy)
    cases same y hy with
    | inl e => rw [e]; exact hs
    | inr h => exact (h.same b 0).trans hs
  | nodes h => exact fun s => (no_solution h b s).elim

/-- **Theorem 4.** If the checker accepts, the property holds. It begins with the problem that the property is false, and without notes. -/
theorem property_holds {g : Graph} {property : Formula} (h : Accepted g (split property.simplify false) []) : Holds g property := by
  intro b
  apply Classical.byContradiction; intro bad
  exact accepted_right h b ((solved_split _ _ _).2 (by simpa using bad)) (by simp [Matters])

end Goint
