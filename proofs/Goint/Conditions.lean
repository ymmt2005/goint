import Goint.Checker

/-!
# Conditions with the same value

This is Theorem 8 of docs/temporal.md. goint replaces conditions before it looks for an answer, and the checker of a proof sees only the new property.
-/

namespace Goint
namespace Finite
variable (g : Finite)

/-- Each kind of a step is one of those in `conds`. -/
def whole : Bool := 0 < g.conds.size && g.stay.all (· < g.conds.size) && g.next.all fun to => to.all (·.2 < g.conds.size)

/-- What takes the place of a condition: false or true if it is that for all kinds, and else the first condition that is the same for all of them. -/
def merged (c : Nat) : Formula :=
  if g.conds.all (c ∉ ·) then .or []
  else if g.whole && g.conds.all (c ∈ ·) then .and []
  else .cond (((List.range c).find? fun d => g.conds.all fun kind => d ∈ kind ↔ c ∈ kind).getD c)

/-- A formula with fewer different conditions. -/
def merge : Formula → Formula
  | .cond c => g.merged c
  | .not a => .not (merge a)
  | .and as => .and (as.map fun a => merge a)
  | .or as => .or (as.map fun a => merge a)
  | .always a => .always (merge a)
  | .eventually a => .eventually (merge a)

/-- Also a number that is no state has such a kind, since the step that stays there has the kind 0. -/
theorem kind_lt (h : g.whole) (s t) : g.kind s t < g.conds.size := by
  simp only [whole, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at h
  obtain ⟨⟨some, stay⟩, next⟩ := h
  simp only [kind, Array.getD_eq_getD_getElem?]; split
  · cases e : g.stay[s]? with
    | none => exact some
    | some k => exact stay k (Array.mem_of_getElem? e)
  · cases e : g.next[s]? with
    | none => exact some
    | some to =>
      cases e' : to.lookup t with
      | none => simpa [e'] using some
      | some k =>
        obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 e'
        simpa [e'] using next _ (Array.mem_of_getElem? e) (t, k) (by simp)

/-- For a step, the value of the new condition is that of the old one. -/
theorem merged_right (c s t) : (g.merged c).eval (g.graph.cond s t) no ↔ g.graph.cond s t c := by
  -- What is so for all kinds in the list and for no conditions at all is so for the step.
  have all {P : List Nat → Prop} (h : ∀ i (_ : i < g.conds.size), P g.conds[i]) (none : g.whole ∨ P []) : P (g.conds.getD (g.kind s t) []) := by
    unfold Array.getD; split
    · exact h ..
    · next no => exact none.resolve_left fun w => no (g.kind_lt w s t)
  unfold merged
  split
  next h => simpa using all (P := (c ∉ ·)) (by simpa using h) (by simp)
  split
  next h => simp at h; simpa using all (P := (c ∈ ·)) h.2 (.inl h.1)
  cases e : (List.range c).find? fun d => g.conds.all fun kind => d ∈ kind ↔ c ∈ kind with
  | none => simp
  | some d => simpa using all (P := fun kind => d ∈ kind ↔ c ∈ kind) (by simpa using List.find?_some e) (by simp)

theorem merged_plain (c) : (g.merged c).plain := by unfold merged; split <;> (try split) <;> simp [Formula.plain]

/-- **Theorem 8.** The new formula has the same value as the old one at each place of each behavior. -/
theorem merge_right (b : Behavior g.graph) (f : Formula) (n) : (g.merge f).holds b.trace n ↔ f.holds b.trace n := by
  induction f using Formula.ind generalizing n with
  | cond c => rw [merge, ← b.value_holds (g.merged_plain c), Formula.holds_cond]; exact g.merged_right c _ _
  | not a ih => simp [merge, ih]
  | and as ih => simp only [merge, Formula.holds_and, List.forall_mem_map]; exact forall₂_congr fun a ha => ih a ha n
  | or as ih => simp only [merge, Formula.holds_or]; exact Formula.exists_map fun a ha => ih a ha n
  | always a ih => simp [merge, ih]
  | eventually a ih => simp [merge, ih]

/-- So a behavior for which one of them is false is one for the other. -/
theorem merged_holds {g : Finite} {property} : Holds g.graph (g.merge property) ↔ Holds g.graph property :=
  forall_congr' fun b => g.merge_right b property 0

/-- A property holds if the checker accepts a proof for the new one. -/
theorem merged_property_holds {g : Finite} {property proof} (h : accepts g (g.merge property) proof) : Holds g.graph property := merged_holds.1 (property_holds h)

end Finite
end Goint
