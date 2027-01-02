import Goint.Model.Semantics

/-!
# What follows from the definition

These are the theorems of docs/gointml.md. A pure function has one result and keeps the state, and a search that finds nothing new has found everything.
-/

namespace Goint.Model

/-! ## Pure functions -/

/-- The state is still the same, if there is no mistake. -/
def End.keeps (s : Value) : End → Prop
  | next σ | ret _ σ => σ.state = s
  | mistake => True

theorem Place.local_way : (p : Place) → p.local → ∃ x, p.way.1 = some x
  | .var x, _ => ⟨x, rfl⟩
  | .field p _, h => p.local_way h

theorem Assigns.local_eval : (as : Assigns) → as.local → ∀ {σ ws}, as.eval σ = some ws → ∀ w ∈ ws, ∃ x, w.1.1 = some x
  | .nil, _, _, _, h => by simp [Assigns.eval] at h; simp [h]
  | .cons p e rest, hl, _, _, h => by
    simp only [Assigns.local, Bool.and_eq_true] at hl
    simp only [Assigns.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, ws, hr, h⟩ := h
    subst h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact p.local_way hl.1
    · exact rest.local_eval hl.2 hr w hw

theorem Store.change_keeps {σ τ : Store} {f x} (h : σ.change f (some x) = some τ) : τ.state = σ.state := by
  simp only [Store.change, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, h⟩ := h
  simp [← h, Store.set]

theorem writes_keep {ws : List ((Option String × List String) × Value)} (hl : ∀ w ∈ ws, ∃ x, w.1.1 = some x) {σ τ : Store}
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
  | .mistake, _, σ => ⟨.mistake, by simp [Stmt.run], trivial⟩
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

/-- Whether these states are all, and nothing is wrong in them or in the steps from them. -/
def closed (m : Model) (states : List Value) : Bool :=
  let known := fun | some s => decide (s ∈ states) | none => false
  !(m.init.after m.zero).isEmpty && (m.init.after m.zero).all known && states.all fun s =>
    (m.step.after s).all known && (m.invariants.all fun i => i.eval ⟨s, []⟩ = some (.bool true)) &&
      (m.step.after s).all fun
        | some t => t = s || m.steps.all fun p => p.eval ⟨s, [("next", t)]⟩ = some (.bool true)
        | none => false

theorem all_of_closed {m : Model} {states : List Value} (h : m.closed states) : ∀ s, m.Reachable s → s ∈ states := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨_, hi⟩, hs⟩ := h
  intro s hr
  induction hr with
  | init h => simpa using hi _ h
  | step _ h ih => simpa using (hs _ ih).1.1 _ h

/-- **Theorem 2.** If a set of states has the initial ones, and also each state that a step leads to from one of them, and nothing is wrong in these states or in the steps from them, the model is right. -/
theorem right_of_closed {m : Model} {states : List Value} (h : m.closed states) : m.Right := by
  have all := all_of_closed h
  simp only [closed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hne, hi⟩, hs⟩ := h
  refine ⟨?_, fun h => by simpa using hi _ h, fun s hr h => by simpa using (hs s (all s hr)).1.1 _ h, fun s hr => (hs s (all s hr)).1.2, fun s t hr h ne p hp => ?_⟩
  case refine_2 =>
    have := (hs s (all s hr)).2 _ h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact this.resolve_left ne p hp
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

theorem reachable_of_states {m : Model} : (n : Nat) → ∀ s ∈ m.states n, m.Reachable s
  | 0, s, h => by
    simp only [states, List.mem_eraseDups, List.mem_filterMap, id] at h
    obtain ⟨_, h, rfl⟩ := h
    exact .init h
  | n + 1, s, h => by
    simp only [states, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_filterMap, id] at h
    rcases h with h | ⟨t, ht, _, h, rfl⟩
    · exact reachable_of_states n s h
    · exact .step (reachable_of_states n t ht) h

/-- Whether some of these states has each observation, and none of them makes one a mistake. -/
def observes (m : Model) (states : List Value) : Bool :=
  m.observations.all fun o => (states.any fun s => o.eval ⟨s, []⟩ = some (.bool true)) && states.all fun s => o.eval ⟨s, []⟩ ≠ none

/-- **Theorem 2**, with the observations and the temporal properties, which need a proof of their own. Here, each of the states must be reachable, or else an observation could be true only in one that is not. -/
theorem ok_of_closed {m : Model} {states : List Value} (hr : ∀ s ∈ states, m.Reachable s) (h : m.closed states) (ho : m.observes states)
    (ht : ∀ t ∈ m.temporal, m.Keeps t) : m.Ok := by
  simp only [observes, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ho
  refine { right_of_closed h with observed := fun o hm => ?_, observable := fun s hs o hm => (ho o hm).2 s (all_of_closed h s hs), temporal := ht }
  obtain ⟨s, hs, hv⟩ := (ho o hm).1
  exact ⟨s, hr s hs, hv⟩

/-- Each state of a behavior is reachable. So a set that has all reachable states has them, too. -/
theorem Behavior.reachable {m : Model} (b : Behavior m) : ∀ n, m.Reachable (b.state n)
  | 0 => .init b.init
  | n + 1 => (b.step n).elim (fun h => h ▸ b.reachable n) fun h => .step (b.reachable n) h

end Model
end Goint.Model
