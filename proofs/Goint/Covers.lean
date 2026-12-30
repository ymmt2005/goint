/-!
# Turns that would only repeat another one

This is Theorem 7 of docs/temporal.md: the notes of a turn say which other ways to search would do the same.

The search itself is not here. `Search` stands for any search that notes each place at which a setting matters, or at which it matters whether somebody has looked at the graph before. Only the work for a look at the graph can depend on this without a note. That the search of goint is one of these is not proved: TestCovers in internal/temporal/search/ways_test.go tries it.
-/

namespace Goint.Covers

/-! ## Ways, and what mattered: as in internal/temporal/search/ways.go -/

inductive Order where
  | undecided | settleLast | casesFirst
deriving DecidableEq

structure Way where
  order : Order
  plain : Bool
deriving DecidableEq

/-- What made a difference in a turn. -/
structure Mattered where
  order : Bool
  plain : Bool
  looked : Bool

/-- Whether another way would do the same as w has done, if this is what mattered. -/
def Way.covers (w : Way) (m : Mattered) (other : Way) : Bool :=
  if w.plain ≠ other.plain ∧ m.plain then false
  else if w.order = other.order then true
  else if m.order ∨ other.order = .undecided then false
  else w.order ≠ .undecided ∨ ¬ m.looked

/-! ## Searches -/

/-- What a search does, step by step. It is the same for all ways, and only the answers to its questions differ. `End` says how it can end. -/
inductive Search (End : Type) where
  | ends (e : End)
  | works (work : Nat) (next : Search End)
  | order (next : Order → Search End)
  | plain (next : Bool → Search End)
  /-- It asks whether somebody has looked at the graph before. -/
  | looked (next : Bool → Search End)
  /-- It looks at the graph. This is no work if somebody has looked before, and the search does not note this. -/
  | look (work : Nat) (next : Search End)

/-- How a turn ends, what it notes, and its work. There is no end if it would need more work than it gets. -/
structure Turn (End : Type) where
  ended : Option End
  mattered : Mattered
  used : Nat

variable {End : Type}

/-- Some work, and then what is left of a turn. -/
def after (n most : Nat) (t : Nat → Turn End) : Turn End :=
  if n ≤ most then let t := t (most - n); { t with used := n + t.used } else ⟨none, ⟨false, false, false⟩, most⟩

/-- A turn that can do at most this work. -/
def Search.run (w : Way) (looked : Bool) : Search End → (most : Nat) → Turn End
  | ends e, _ => ⟨some e, ⟨false, false, false⟩, 0⟩
  | works n next, most => after n most (next.run w looked)
  | order next, most => let t := (next w.order).run w looked most; { t with mattered := { t.mattered with order := true } }
  | plain next, most => let t := (next w.plain).run w looked most; { t with mattered := { t.mattered with plain := true } }
  | .looked next, most => let t := (next looked).run w looked most; { t with mattered := { t.mattered with looked := true } }
  | look n next, most => after (if looked then 0 else n) most (next.run w true)

/-- Two ways do the same in all, also the same work, if they differ only in what the first one has not noted, and if somebody has looked before for both or for none. -/
theorem run_same (s : Search End) (w w' : Way) (l most) (order : (s.run w l most).mattered.order → w.order = w'.order)
    (plain : (s.run w l most).mattered.plain → w.plain = w'.plain) : s.run w' l most = s.run w l most := by
  induction s generalizing l most with
  | ends => rfl
  | works n next ih =>
    simp only [Search.run, after] at *
    by_cases le : n ≤ most
    · simp only [le, ite_true] at *; rw [ih _ _ order plain]
    · simp only [le, ite_false]
  | look n next ih =>
    simp only [Search.run, after] at *
    generalize (if l then 0 else n) = cost at *
    by_cases le : cost ≤ most
    · simp only [le, ite_true] at *; rw [ih _ _ order plain]
    · simp only [le, ite_false]
  | order next ih => simp only [Search.run] at *; rw [← order trivial, ih _ _ _ (fun _ => order trivial) plain]
  | plain next ih => simp only [Search.run] at *; rw [← plain trivial, ih _ _ _ order (fun _ => plain trivial)]
  | looked next ih => simp only [Search.run] at *; rw [ih _ _ _ order plain]

/-- If somebody has looked only for the first one, the other one can need more work. But with enough of it, it ends in the same way. -/
theorem run_ends (s : Search End) (w w' : Way) (l l' most) (h : (s.run w l most).ended = some e) (order : (s.run w l most).mattered.order → w.order = w'.order)
    (plain : (s.run w l most).mattered.plain → w.plain = w'.plain) (looked : (s.run w l most).mattered.looked → l = l') :
    ∃ enough, ∀ more, enough ≤ more → (s.run w' l' more).ended = some e := by
  induction s generalizing l l' most with
  | ends => exact ⟨0, fun _ _ => h⟩
  | works n next ih =>
    simp only [Search.run, after] at *
    by_cases le : n ≤ most
    · simp only [le, ite_true] at *
      obtain ⟨enough, all⟩ := ih _ _ _ h order plain looked
      exact ⟨n + enough, fun more m => by rw [ite_eq_left (by omega)]; exact all _ (by omega)⟩
    · simp [le] at h
  | look n next ih =>
    simp only [Search.run, after] at *
    generalize (if l then 0 else n) = cost at *
    by_cases le : cost ≤ most
    · simp only [le, ite_true] at *
      obtain ⟨enough, all⟩ := ih true true _ h order plain fun _ => rfl
      refine ⟨n + enough, fun more m => ?_⟩
      have less : (if l' then 0 else n) ≤ n := by split <;> omega
      rw [ite_eq_left (by omega)]; exact all _ (by omega)
    · simp [le] at h
  | order next ih => simp only [Search.run] at *; rw [← order trivial]; exact ih _ _ _ _ h (fun _ => order trivial) plain looked
  | plain next ih => simp only [Search.run] at *; rw [← plain trivial]; exact ih _ _ _ _ h order (fun _ => plain trivial) looked
  | looked next ih => simp only [Search.run] at *; cases looked trivial; exact ih _ _ _ _ h order plain (fun _ => rfl)

/-- What the quick look of the undecided way does if it finds no violation: its notes and its work, and whether it has looked at the graph. -/
structure Quick where
  mattered : Mattered
  used : Nat
  looked : Bool

/-- A turn. Only the undecided way begins with a quick look. -/
def Search.turn (s : Search End) (quick : Quick) (most : Nat) (w : Way) : Turn End :=
  if w.order = .undecided then
    if quick.used ≤ most then
      let t := s.run w quick.looked (most - quick.used)
      let m := quick.mattered
      ⟨t.ended, ⟨m.order || t.mattered.order, m.plain || t.mattered.plain, m.looked || t.mattered.looked⟩, quick.used + t.used⟩
    else ⟨none, quick.mattered, most⟩
  else s.run w false most

/-- **Theorem 7.** Let a turn of the way w say that it covers another way, which has no quick look. If the turn ended, the other way ends in the same way once it can do enough work. If w has no quick look either, both do the same with the same work, also if it was not enough. -/
theorem covers_right (s : Search End) (quick : Quick) (most : Nat) {w other : Way} (no : other.order ≠ .undecided) (covers : w.covers (s.turn quick most w).mattered other) :
    (∀ e, (s.turn quick most w).ended = some e → ∃ enough, ∀ more, enough ≤ more → (s.turn quick more other).ended = some e) ∧
    (w.order ≠ .undecided → s.turn quick most other = s.turn quick most w) := by
  constructor
  · intro e h
    by_cases yes : w.order = .undecided
    · have differ : Order.undecided ≠ other.order := fun x => no x.symm
      simp only [Search.turn, no, yes, ite_true, ite_false] at h covers ⊢
      by_cases le : quick.used ≤ most
      · simp only [le, ite_true] at h covers
        refine run_ends s w other _ _ _ h (fun m => ?_) (fun m => ?_) (fun m => ?_) <;> simp only [Way.covers, yes, m] at covers <;> simp_all
      · simp [le] at h
    · simp only [Search.turn, no, yes, ite_false] at h covers ⊢
      refine run_ends s w other _ _ _ h (fun m => ?_) (fun m => ?_) (fun _ => rfl) <;> simp only [Way.covers, m] at covers <;> simp_all
  · intro yes
    simp only [Search.turn, no, yes, ite_false] at *
    refine run_same s w other _ _ (fun m => ?_) (fun m => ?_) <;> simp only [Way.covers, m] at covers <;> simp_all

/-- So no turn of the other way has another end, whatever its work. goint needs this to leave out all turns of a way that would come to the same limit. -/
theorem no_other_end (s : Search End) (quick : Quick) (most : Nat) {w other : Way} (no : other.order ≠ .undecided) (covers : w.covers (s.turn quick most w).mattered other)
    (h : (s.turn quick most w).ended = some e) (h' : (s.turn quick most' other).ended = some e') : e' = e := by
  obtain ⟨n, all⟩ := (covers_right s quick most no covers).1 e h
  simp only [Search.turn, no, ite_false] at h' all
  obtain ⟨n', all'⟩ := run_ends s other other _ _ _ h' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact Option.some.inj ((all' (max n n') (by omega)).symm.trans (all (max n n') (by omega)))

end Goint.Covers
