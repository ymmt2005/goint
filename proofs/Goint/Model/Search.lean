import Goint.Model.Semantics

/-!
# What follows from the definition

These are the theorems of docs/go-models.md. A pure function has one result and keeps the state, and a search that finds nothing new has found everything.
-/

namespace Goint.Model

/-! ## Pure functions -/

/-- The state is still the same, if there is no mistake. -/
def End.keeps (s : Value) : End → Prop
  | next σ | ret _ σ => σ.state = s
  | mistake => True

theorem Place.local_eval : (p : Place) → p.local → ∀ {σ w}, p.eval σ = some w → ∃ x, w.1 = some x
  | .var x, _, _, _, h => ⟨x, by simp [Place.eval] at h; simp [← h]⟩
  | .field p _, hp, _, _, h => by
    simp only [Place.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, h⟩ := h
    simpa [← h] using p.local_eval hp ha
  | .key p _, hp, _, _, h => by
    simp only [Place.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, _, _, h⟩ := h
    simpa [← h] using p.local_eval hp ha

theorem Assigns.local_eval : (as : Assigns) → as.local → ∀ {σ ws}, as.eval σ = some ws → ∀ w ∈ ws, ∃ x, w.1.1 = some x
  | .nil, _, _, _, h => by simp [Assigns.eval] at h; simp [h]
  | .cons p e rest, hl, _, _, h => by
    simp only [Assigns.local, Bool.and_eq_true] at hl
    simp only [Assigns.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, _, _, ws, hr, h⟩ := h
    subst h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact p.local_eval hl.1 ha
    · exact rest.local_eval hl.2 hr w hw

theorem Store.change_keeps {σ τ : Store} {f x} (h : σ.change f (some x) = some τ) : τ.state = σ.state := by
  simp only [Store.change, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, h⟩ := h
  simp [← h, Store.set]

theorem writes_keep {ws : List ((Option String × List Sel) × Value)} (hl : ∀ w ∈ ws, ∃ x, w.1.1 = some x) {σ τ : Store}
    (h : ws.foldlM (fun τ ((x, way), v) => τ.change (Value.write v way) x) σ = some τ) : τ.state = σ.state := by
  induction ws generalizing σ with
  | nil => simp at h; simp [h]
  | cons w ws ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ρ, hρ, h⟩ := h
    obtain ⟨x, hx⟩ := hl w (by simp)
    rw [ih (fun w hw => hl w (by simp [hw])) h]
    exact Store.change_keeps (hx ▸ hρ)

/-- If each of two parts ends in one way and keeps the state, so do both together. -/
theorem bind_keeps {ends : List End} {f : Store → List End} {s : Value} (h : ∃ e, ends = [e] ∧ e.keeps s)
    (hf : ∀ σ, σ.state = s → ∃ e, f σ = [e] ∧ e.keeps s) : ∃ e, ends.flatMap (End.bind f) = [e] ∧ e.keeps s := by
  obtain ⟨e, rfl, he⟩ := h
  cases e with
  | next σ => simpa [End.bind] using hf σ he
  | ret v σ => exact ⟨_, by simp [End.bind], he⟩
  | mistake => exact ⟨_, by simp [End.bind], he⟩

/-- **Theorem 1.** A pure body ends in exactly one way, and does not change the state. -/
theorem pure_run : (b : Stmt) → b.pure → ∀ σ, ∃ e, b.run σ = [e] ∧ e.keeps σ.state
  | .skip, _, σ => ⟨.next σ, by simp [Stmt.run], rfl⟩
  | .ret, _, σ => ⟨.ret none σ, by simp [Stmt.run], rfl⟩
  | .give e, _, σ => by
    unfold Stmt.run; split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, trivial⟩
  | .seq a b, h, σ => by
    simp only [Stmt.pure, Bool.and_eq_true] at h
    unfold Stmt.run
    exact bind_keeps (pure_run a h.1 σ) fun τ hτ => hτ ▸ pure_run b h.2 τ
  | .assign as, h, σ => by
    unfold Stmt.run; split
    · next τ hτ =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hτ
      obtain ⟨ws, hw, hτ⟩ := hτ
      exact ⟨_, rfl, writes_keep (as.local_eval h hw) hτ⟩
    · exact ⟨_, rfl, trivial⟩
  | .delete p k, h, σ => by
    unfold Stmt.run; split
    · next τ hτ =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hτ
      obtain ⟨⟨x, way⟩, hw, _, _, hτ⟩ := hτ
      obtain ⟨y, hy⟩ := p.local_eval h hw
      simp only at hy; subst hy
      exact ⟨_, rfl, Store.change_keeps hτ⟩
    · exact ⟨_, rfl, trivial⟩
  | .ite c a b, h, σ => by
    simp only [Stmt.pure, Bool.and_eq_true] at h
    unfold Stmt.run; split
    · exact pure_run a h.1 σ
    · exact pure_run b h.2 σ
    · exact ⟨_, rfl, trivial⟩
  | .range x n body, h, σ => by
    unfold Stmt.run; split
    · next n _ =>
      suffices ∀ (is : List Nat) (ends : List End), (∃ e, ends = [e] ∧ e.keeps σ.state) →
          ∃ e, is.foldl (fun ends (i : Nat) => ends.flatMap (End.bind fun τ => body.run (τ.set x (.int i)))) ends = [e] ∧ e.keeps σ.state from
        this _ _ ⟨_, rfl, rfl⟩
      intro is
      induction is with
      | nil => exact fun _ h => h
      | cons i is ih =>
        intro ends he
        exact ih _ (bind_keeps he fun τ hτ => hτ ▸ pure_run body h (τ.set x (.int i)))
    · exact ⟨_, rfl, trivial⟩

/-! ## The search -/

namespace Model

/-- Whether these states are all, and nothing is wrong with any of them. -/
def closed (m : Model) (states : List Value) : Bool :=
  let known := fun | some s => decide (s ∈ states) | none => false
  !(m.init.after m.zero).isEmpty && (m.init.after m.zero).all known && states.all fun s =>
    (m.step.after s).all known && m.invariants.all fun i => i.eval ⟨s, []⟩ = some (.bool true)

/-- **Theorem 2.** If a set of states has the initial ones, and also each state that a step leads to from one of them, a model without a mistake in these states is right in all that it can reach. -/
theorem right_of_closed {m : Model} {states : List Value} (h : m.closed states) : m.Right := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hne, hi⟩, hs⟩ := h
  have all : ∀ s, m.Reachable s → s ∈ states := by
    intro s hr
    induction hr with
    | init h => simpa using hi _ h
    | step _ h ih => simpa using (hs _ ih).1 _ h
  refine ⟨?_, fun h => by simpa using hi _ h, fun s hr h => by simpa using (hs s (all s hr)).1 _ h, fun s hr => (hs s (all s hr)).2⟩
  cases e : m.init.after m.zero with
  | nil => simp [e] at hne
  | cons a l =>
    cases a with
    | none => simpa using hi none (by simp [e])
    | some s => exact ⟨s, .init (by simp [e])⟩

/-- All states with at most n steps. -/
def states (m : Model) : Nat → List Value
  | 0 => ((m.init.after m.zero).filterMap id).eraseDups
  | n + 1 => let old := m.states n; (old ++ old.flatMap fun s => (m.step.after s).filterMap id).eraseDups

end Model
end Goint.Model
