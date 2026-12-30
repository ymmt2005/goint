/-!
# Turns

This is Theorem 6 of docs/temporal.md: goint has an answer if one of the ways to search has one. The work for it is at most a constant, or a constant times the work of this way.

`round` and `rounds` are a model of `rounds.decide` in internal/temporal/search/ways.go. A way is only what it does alone, since a turn sees nothing of the others.
-/

namespace Goint.Turns

/-- What a way to search does alone: the work until it ends, and its answer. It ends without one if it comes to a limit. Some ways never end. -/
abbrev Way (α : Type) := Option (Nat × Option α)

variable {α : Type}

/-- The way ends within this work. If so, this is its answer. -/
def Way.within (w : Way α) (work : Nat) : Option (Option α) := match w with
  | some (n, answer) => if n ≤ work then some answer else none
  | none => none

/-- The work of a turn that can do at most this. -/
def Way.used (w : Way α) (work : Nat) : Nat := match w with
  | some (n, _) => min n work
  | none => work

/-- What the turns of some ways come to: an answer, or the ways that are not out. Also their work. -/
structure Result (α : Type) where
  answer : Option α
  left : List (Way α)
  used : Nat

/-- One round, until a way has an answer. The first way that is not out has a turn with the work `most`, and each one after it a turn with `less`. A way that comes to a limit is out. -/
def round (most less : Nat) : List (Way α) → Result α
  | [] => ⟨none, [], 0⟩
  | w :: ws => match w.within most with
    | some (some a) => ⟨some a, [], w.used most⟩
    | some none => let r := round most less ws; { r with used := w.used most + r.used }
    | none => let r := round less less ws; ⟨r.answer, w :: r.left, w.used most + r.used⟩

/-- Some rounds, one after the other. `next` is the work of the next round. The result is the answer and all work. There is none if goint would go on, or gives up. -/
def rounds (next : Nat → Nat) (share : Nat) : (count work : Nat) → List (Way α) → Option (α × Nat)
  | 0, _, _ => none
  | count + 1, work, ws => let r := round work (work / share) ws
    match r.answer with
    | some a => some (a, r.used)
    | none => (rounds next share count (next work) r.left).map fun x => (x.1, r.used + x.2)

/-- One of the ways has the answer a after the work n. -/
def Has (ws : List (Way α)) (n : Nat) (a : α) : Prop := some (n, some a) ∈ ws

theorem used_le (w : Way α) (work) : w.used work ≤ work := by
  unfold Way.used; split <;> omega

theorem within_some {w : Way α} (h : w.within work = some (some a)) : ∃ n, w = some (n, some a) := by
  unfold Way.within at h; split at h
  · split at h <;> simp_all
  · simp at h

/-- A round adds no way, and takes none out that has an answer. -/
theorem round_right (le : less ≤ most) (ws : List (Way α)) : (round most less ws).used ≤ ws.length * most ∧ (round most less ws).left.Sublist ws ∧
    (∀ a, (round most less ws).answer = some a → ∃ n, Has ws n a) ∧
    ((round most less ws).answer = none → ∀ n a, Has ws n a → less < n ∧ Has (round most less ws).left n a) := by
  induction ws generalizing most with
  | nil => simp [round, Has]
  | cons w ws ih =>
    have := used_le w most
    have := Nat.add_one_mul ws.length most
    simp only [Has, List.mem_cons, List.length_cons] at *
    rw [round]; split <;> simp only [List.mem_cons]
    · next h => obtain ⟨n, rfl⟩ := within_some h; exact ⟨by omega, by simp, fun a h => ⟨n, .inl (by simp_all)⟩, by simp⟩
    · next h =>
      obtain ⟨used, sub, answer, none⟩ := ih le
      refine ⟨by omega, sub.cons _, fun a h => (answer a h).imp fun _ => .inr, fun e n a h' => none e n a (h'.resolve_left ?_)⟩
      rintro rfl; simp [Way.within] at h
    · next h =>
      obtain ⟨used, sub, answer, none⟩ := ih (Nat.le_refl less)
      have := Nat.mul_le_mul_left ws.length le
      refine ⟨by omega, sub.cons_cons _, fun a h => (answer a h).imp fun _ => .inr, fun e n a h' => ?_⟩
      rcases h' with rfl | h'
      · simp [Way.within] at h; exact ⟨by omega, .inl rfl⟩
      · exact (none e n a h').imp_right .inr

/-- Theorem 6 for any rounds in which each has at least twice and at most `more` times the work of the one before. The way with an answer has it after the work n. -/
theorem rounds_right {next : Nat → Nat} (share more : Nat) (hs : 0 < share) (twice : ∀ b, 2 * b ≤ next b) (first : Nat) (pos : 0 < first)
    (most : ∀ b, first ≤ b → next b ≤ more * b) (ws : List (Way α)) (h : Has ws n a) :
    ∃ count a' used, rounds next share count first ws = some (a', used) ∧ (∃ m, Has ws m a') ∧ used ≤ 2 * (ws.length * max first (more * (share * n))) := by
  -- missing is how much more work a round needs, so that the turn of this way is long enough. The number of ways can get smaller, so k is what it was at first.
  suffices ∀ k missing work (ws : List (Way α)), ws.length ≤ k → first ≤ work → share * n - work ≤ missing → Has ws n a →
      ∃ count a' used, rounds next share count work ws = some (a', used) ∧ (∃ m, Has ws m a') ∧ used + k * work ≤ 2 * (k * max work (more * (share * n))) by
    obtain ⟨count, a', used, e, m, le⟩ := this _ _ first ws (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) h
    exact ⟨count, a', used, e, m, by omega⟩
  intro k missing
  induction missing using Nat.strongRecOn with | ind missing ih => ?_
  intro work ws hk hf hm h
  obtain ⟨used, sub, answer, none⟩ := round_right (Nat.div_le_self work share) ws
  have := Nat.mul_le_mul_right work hk
  cases e : (round work (work / share) ws).answer with
  | some a' =>
    have := Nat.mul_le_mul_left k (Nat.le_max_left work (more * (share * n)))
    exact ⟨1, a', _, by simp only [rounds, e]; rfl, answer a' e, by omega⟩
  | none =>
    obtain ⟨lt, h'⟩ := none e n a h
    have lt : work < share * n := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hs).1 lt
    have t := twice work
    have m : next work ≤ more * (share * n) := Nat.le_trans (most work hf) (Nat.mul_le_mul_left _ (Nat.le_of_lt lt))
    obtain ⟨count, a', used', e', ⟨m', hm'⟩, le⟩ := ih (share * n - next work) (by omega) (next work) _ (Nat.le_trans sub.length_le hk) (by omega) (Nat.le_refl _) h'
    refine ⟨count + 1, a', _, by simp only [rounds, e, e']; rfl, ⟨m', sub.subset hm'⟩, ?_⟩
    have := Nat.mul_le_mul_left k t
    rw [Nat.max_eq_right m] at le; rw [Nat.max_eq_right (by omega)]
    simp only [Nat.mul_left_comm k 2] at this; omega

/-- The work of the next round in goint: `rounds.next` in ways.go. -/
def next (second work : Nat) : Nat := max second (4 * work)

/-- **Theorem 6** for the rounds of goint. By Theorem 4 and the checker of a loop, all ways with an answer have the same one. -/
theorem goint_answers {first second share : Nat} (pos : 0 < first) (hs : 0 < share) (ws : List (Way α)) (h : Has ws n a) (same : ∀ m a', Has ws m a' → a' = a) :
    ∃ count used, rounds (next second) share count first ws = some (a, used) ∧ used ≤ 2 * (ws.length * max first (max 4 ((second + first - 1) / first) * (share * n))) := by
  obtain ⟨count, a', used, e, ⟨m, hm⟩, le⟩ := rounds_right (next := next second) share (max 4 ((second + first - 1) / first)) hs (by unfold next; omega) first pos (fun b hb => by
    unfold next
    have := Nat.mul_le_mul_right b (Nat.le_max_left 4 ((second + first - 1) / first))
    have := Nat.mul_le_mul_right b (Nat.le_max_right 4 ((second + first - 1) / first))
    have := Nat.mul_le_mul_left ((second + first - 1) / first) hb
    have := Nat.div_add_mod' (second + first - 1) first
    have := Nat.mod_lt (second + first - 1) pos
    omega) ws h
  exact ⟨count, used, same m a' hm ▸ e, le⟩

end Goint.Turns
