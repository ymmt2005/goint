import Goint.Graph
import Goint.Witness

/-!
# Nodes, bits and marks

These are the sections "Bits" and "The condition of a loop" of docs/temporal.md, with Lemmas 2 and 3 and Theorem 1.
-/

namespace Goint
namespace Formula

/-- The formula begins with a temporal operator. -/
def isPart : Formula → Bool
  | always _ | eventually _ => true
  | _ => false

def isAlways : Formula → Bool
  | always _ => true
  | _ => false

/-- Each `always` and `eventually` in the formula is in the list, or below one that is. -/
def covered (parts : List Formula) : Formula → Bool
  | cond _ => true
  | not a => a.covered parts
  | and as => as.all fun a => a.covered parts
  | or as => as.all fun a => a.covered parts
  | always a => decide (always a ∈ parts)
  | eventually a => decide (eventually a ∈ parts)

/-- What is below the first temporal operator. -/
def inner : Formula → Formula
  | always a | eventually a => a
  | a => a

/-- The formula is steady, and all below the two operators of each mark is `ok`. -/
def ofMarks (ok : Formula → Bool) : Formula → Bool
  | not a => a.ofMarks ok
  | and as => as.all fun a => a.ofMarks ok
  | or as => as.all fun a => a.ofMarks ok
  | always (eventually a) | eventually (always a) => ok a
  | _ => false

end Formula

open Formula

/-- The mark of a part, or that of a steady `always(eventually(a))` or `eventually(always(a))`. -/
inductive Mark where
  | part (f : Formula)
  | often (f : Formula)
deriving DecidableEq

/-- The parts of a problem. Those in `free` have a bit in each node. A fixed one has the same value in all nodes: true for `always(a)`, and false for `eventually(a)`. -/
structure Parts where
  free : List Formula
  fixed : List Formula

def Parts.all (ps : Parts) : List Formula := ps.free ++ ps.fixed

/-- A state with a bit for each free part. -/
structure Node (g : Graph) (ps : Parts) where
  state : g.State
  bit : Fin ps.free.length → Bool

/-- The value of a part in a node. A formula without a bit is false here, as in the checker of goint. So a proof needs point 2 of the section "The checks". -/
def Node.value {g : Graph} {ps : Parts} (x : Node g ps) (f : Formula) : Prop :=
  if h : ps.free.idxOf f < ps.free.length then x.bit ⟨_, h⟩ else f ∈ ps.fixed ∧ f.isAlways

/-- The rule for the bit of a part, for a step from a node with the bits `now` to one with the bits `next`. -/
def Fits (cond : Nat → Prop) (now next : Formula → Prop) : Formula → Prop
  | always a => now (always a) ↔ a.eval cond now ∧ next (always a)
  | eventually a => now (eventually a) ↔ a.eval cond now ∨ next (eventually a)
  | _ => True

/-- The marks of a step from a node with some bits. -/
def HasMark (cond : Nat → Prop) (now : Formula → Prop) : Mark → Prop
  | .part (always a) => ¬ a.eval cond now ∨ now (always a)
  | .part (eventually a) => a.eval cond now ∨ ¬ now (eventually a)
  | .part _ => True
  | .often (always (eventually a)) => a.eval cond now
  | .often (eventually (always a)) => ¬ a.eval cond now
  | .often _ => False

/-- All steps between nodes that are allowed, with their marks. -/
def Allowed (g : Graph) (ps : Parts) (s : Step (Node g ps) Mark) : Prop :=
  g.step s.src.state s.dst.state ∧ (∀ f ∈ ps.all, Fits (g.cond s.src.state s.dst.state) s.src.value s.dst.value f) ∧
    s.marks = HasMark (g.cond s.src.state s.dst.state) s.src.value

/-- A node with an initial state in which the conditions and the parts of the problem have the values that they should have. A condition gets its value from some step. -/
def Start (g : Graph) (ps : Parts) (p : Problem) (x : Node g ps) : Prop :=
  g.initial x.state ∧ (∀ f ∈ p, f.1 ∈ ps.all → (x.value f.1 ↔ f.2 = true)) ∧
    ∃ t, g.step x.state t ∧ ∀ f ∈ p, f.1.plain → (g.value f.1 x.state t ↔ f.2 = true)

/-- The demand that a formula made of marks has a value. Any other formula demands nothing. -/
def demand : Formula → Bool → Demand Mark
  | .not a, v => demand a !v
  | .and as, true => .and (as.map fun a => demand a true)
  | .and as, false => .or (as.map fun a => demand a false)
  | .or as, true => .or (as.map fun a => demand a true)
  | .or as, false => .and (as.map fun a => demand a false)
  | .always (.eventually a), v => .mark (.often (.always (.eventually a))) v
  | .eventually (.always a), v => .mark (.often (.eventually (.always a))) !v
  | _, _ => .and []

/-- The marks that must occur infinitely often, and formulas made of marks that must have their values. -/
def conditionOf (marks : List Formula) (wants : Problem) : Condition Mark :=
  marks.map (fun f => .mark (.part f) true) ++ wants.map fun x => demand x.1 x.2

theorem met_conditionOf {marks : List Formula} {wants : Problem} {often} :
    (conditionOf marks wants).Met often ↔ (∀ f ∈ marks, often (.part f)) ∧ ∀ x ∈ wants, (demand x.1 x.2).holds often := by
  simp [conditionOf, Condition.Met, or_imp, forall_and]

/-- `split` changes nothing about what a formula demands. -/
theorem met_split_wants (f : Formula) (v) (often) : (∀ x ∈ split f v, (demand x.1 x.2).holds often) ↔ (demand f v).holds often := by
  induction f using Formula.ind generalizing v with
  | not a ih => rw [split, demand]; exact ih _
  | and as ih =>
    cases v with
    | true => simp only [split, demand, Demand.holds_and, List.mem_flatMap, forall_exists_index, and_imp, List.forall_mem_map]
              exact ⟨fun h a ha => (ih a ha true).1 fun x hx => h x a ha hx, fun h x a ha hx => (ih a ha true).2 (h a ha) x hx⟩
    | false => simp [split]
  | or as ih =>
    cases v with
    | false => simp only [split, demand, Demand.holds_and, List.mem_flatMap, forall_exists_index, and_imp, List.forall_mem_map]
               exact ⟨fun h a ha => (ih a ha false).1 fun x hx => h x a ha hx, fun h x a ha hx => (ih a ha false).2 (h a ha) x hx⟩
    | true => simp [split]
  | _ => simp [split]

/-- The formulas of a problem about which a start says nothing. -/
def Parts.rest (ps : Parts) (p : Problem) : Problem := p.filter fun x => !x.1.plain && x.1 ∉ ps.all

/-- The condition of a problem. -/
def condition (ps : Parts) (p : Problem) : Condition Mark := conditionOf ps.free (ps.rest p)

theorem met_condition {ps : Parts} {p : Problem} {often} :
    (condition ps p).Met often ↔ (∀ f ∈ ps.free, often (.part f)) ∧ ∀ x ∈ p, ¬ x.1.plain ∧ x.1 ∉ ps.all → (demand x.1 x.2).holds often := by
  simp [condition, Parts.rest, met_conditionOf]

/-- If the marks in a formula say what they should, its demand is true if and only if it has the value. -/
theorem holds_demand {ok often w} (always : ∀ a, ok a → (often (.often (.always (.eventually a))) ↔ (Formula.always (.eventually a)).holds w 0))
    (eventually : ∀ a, ok a → (often (.often (.eventually (.always a))) ↔ ¬ (Formula.eventually (.always a)).holds w 0))
    (f : Formula) (h : f.ofMarks ok) (v) : (demand f v).holds often ↔ (f.holds w 0 ↔ v = true) := by
  induction f using Formula.ind generalizing v with
  | cond => simp [ofMarks] at h
  | not a ih => rw [demand, ih (by simpa [ofMarks] using h)]; cases v <;> simp
  | and as ih | or as ih =>
    simp only [ofMarks, List.all_eq_true] at h
    have ih := fun v a ha => ih a ha (h a ha) v
    cases v <;> simp only [demand, Demand.holds_and, Demand.holds_or, List.forall_mem_map, exists_map (ih _)]
    all_goals simp +contextual [ih]
  | always a => cases a <;> simp only [ofMarks, Bool.false_eq_true] at h; rw [demand, Demand.holds_mark, always _ h]
  | eventually a => cases a <;> simp only [ofMarks, Bool.false_eq_true] at h; rw [demand, Demand.holds_mark, eventually _ h]; cases v <;> simp

/-! ## Lemma 2: from a behavior to a path -/

/-- The bits that are the values of their formulas. -/
def trueBits (w : Nat → Nat → Prop) (n : Nat) (f : Formula) : Prop := f.holds w n

theorem eval_trueBits (w n) (f : Formula) : f.eval (w n) (trueBits w n) ↔ f.holds w n := eval_holds w n f

/-- **Lemma 2**, first half: if each bit is the value of its part, all steps are allowed. -/
theorem fits_trueBits (w n) (f : Formula) : Fits (w n) (trueBits w n) (trueBits w (n + 1)) f := by
  cases f with
  | always a =>
    simp only [Fits, eval_trueBits]; simp only [trueBits, holds_always]
    exact ⟨fun h => ⟨h n (Nat.le_refl n), fun m hm => h m (by omega)⟩,
      fun ⟨h, h'⟩ m hm => if e : m = n then e ▸ h else h' m (by omega)⟩
  | eventually a =>
    simp only [Fits, eval_trueBits]; simp only [trueBits, holds_eventually]
    constructor
    · rintro ⟨m, hm, h⟩
      exact if e : m = n then .inl (e ▸ h) else .inr ⟨m, by omega, h⟩
    · rintro (h | ⟨m, hm, h⟩)
      · exact ⟨n, Nat.le_refl n, h⟩
      · exact ⟨m, by omega, h⟩
  | _ => trivial

/-- The mark occurs infinitely often if each bit is the value of its part. -/
def TrueOften (w : Nat → Nat → Prop) (i : Mark) : Prop := ∀ n, ∃ m, n ≤ m ∧ HasMark (w m) (trueBits w m) i

/-- **Lemma 2**, second half: the mark of each part occurs infinitely often. -/
theorem often_trueBits (w) (f : Formula) : TrueOften w (.part f) := by
  intro n
  cases f with
  | always a =>
    simp only [HasMark, eval_trueBits]
    by_cases h : (always a).holds w n
    · exact ⟨n, Nat.le_refl n, .inr h⟩
    · simp only [holds_always, Classical.not_forall] at h
      obtain ⟨m, hm, h⟩ := h; exact ⟨m, hm, .inl h⟩
  | eventually a =>
    simp only [HasMark, eval_trueBits]
    by_cases h : (eventually a).holds w n
    · simp only [holds_eventually] at h
      obtain ⟨m, hm, h⟩ := h; exact ⟨m, hm, .inl h⟩
    · exact ⟨n, Nat.le_refl n, .inr h⟩
  | _ => exact ⟨n, Nat.le_refl n, trivial⟩

/-- A fixed part has the same value everywhere. -/
theorem fixed_same {w} {f : Formula} (part : f.isPart) (h : f.holds w 0 ↔ f.isAlways = true) (n) : f.holds w n ↔ f.isAlways = true := by
  cases f with
  | always a => simp only [isAlways, iff_true, holds_always] at *; exact fun m _ => h m (Nat.zero_le m)
  | eventually a => simp only [isAlways, Bool.false_eq_true, iff_false, holds_eventually, not_exists, not_and] at *; exact fun m _ => h m (Nat.zero_le m)
  | _ => simp [isPart] at part

/-- The parts are enough for a problem. This is point 2 of the section "The checks". -/
structure Parts.Enough (ps : Parts) (p : Problem) : Prop where
  part : ∀ f ∈ ps.free, f.isPart
  /-- A part can be fixed if it is a formula of the problem with this value. -/
  fixable : ∀ f ∈ ps.fixed, f.isPart ∧ (f, f.isAlways) ∈ p
  /-- Each temporal operator below that of a part has a bit, too. -/
  below : ∀ f ∈ ps.all, f.inner.covered ps.all
  /-- Each formula of the problem has no temporal operator, or is a part, or is made of marks. -/
  known : ∀ x ∈ p, x.1.plain ∨ x.1 ∈ ps.all ∨ x.1.ofMarks (covered ps.all)

theorem Parts.Enough.ofMarks {ps : Parts} {p : Problem} (enough : ps.Enough p) (h : x ∈ p) (hs : ¬ x.1.plain ∧ x.1 ∉ ps.all) : x.1.ofMarks (covered ps.all) :=
  ((enough.known x h).resolve_left hs.1).resolve_left hs.2

section
variable {parts : List Formula} {c : Nat → Prop} {now now' : Formula → Prop} (same : ∀ f ∈ parts, (now f ↔ now' f))
include same

/-- `eval` asks only for the bits of what is covered. -/
theorem eval_same (f : Formula) (h : f.covered parts) : f.eval c now ↔ f.eval c now' := by
  induction f using Formula.ind with
  | cond => simp
  | not a ih => simp [ih (by simpa [covered] using h)]
  | and as ih => simp only [covered, List.all_eq_true] at h; simp only [eval_and]; exact forall₂_congr fun a ha => ih a ha (h a ha)
  | or as ih =>
    simp only [covered, List.all_eq_true] at h
    simp only [eval_or]; exact exists_congr fun a => and_congr_right fun ha => ih a ha (h a ha)
  | always a | eventually a => simp only [covered, decide_eq_true_eq] at h; simpa using same _ h

theorem fits_same (same' : ∀ f ∈ parts, (next f ↔ next' f)) {f} (hf : f ∈ parts) (h : f.inner.covered parts) : Fits c now next f ↔ Fits c now' next' f := by
  cases f <;> simp only [Fits, inner] at h ⊢
  all_goals rw [same _ hf, same' _ hf, eval_same same _ h]

theorem hasMark_same {f} (hf : f ∈ parts) (h : f.inner.covered parts) : HasMark c now (.part f) ↔ HasMark c now' (.part f) := by
  cases f <;> simp only [HasMark, inner] at h ⊢
  all_goals rw [same _ hf, eval_same same _ h]
end

section
variable {g : Graph} (b : Behavior g) (ps : Parts)

open Classical in
/-- The node of a place of a behavior: each bit is the value of its part. -/
noncomputable def Behavior.node (n : Nat) : Node g ps := ⟨b.state n, fun i => decide (ps.free[i].holds b.trace n)⟩

variable {ps} {p : Problem} (enough : ps.Enough p) (s : p.Solved b.trace)
include enough s

theorem Behavior.node_value (n) : ∀ f ∈ ps.all, ((b.node ps n).value f ↔ trueBits b.trace n f) := by
  intro f hf
  unfold Node.value; split
  next h => simp [node, trueBits, List.getElem_idxOf]
  next h =>
    have hf : f ∈ ps.fixed := (List.mem_append.1 hf).resolve_left fun hf => h (List.idxOf_lt_length_of_mem hf)
    simp only [hf, true_and]; exact (fixed_same (enough.fixable f hf).1 (s _ (enough.fixable f hf).2) n).symm

/-- The path of nodes of a behavior. -/
noncomputable def Behavior.path : Path (Allowed g ps) where
  step n := ⟨b.node ps n, b.node ps (n + 1), HasMark (b.trace n) (b.node ps n).value⟩
  inside n := ⟨b.step n, fun f hf => (fits_same (b.node_value enough s n) (b.node_value enough s (n + 1)) hf (enough.below f hf)).2 (fits_trueBits b.trace n f), rfl⟩
  next _ := rfl

/-- **Theorem 1**, from left to right: a behavior that solves a problem has a path from a start that meets the condition. -/
theorem path_of_solution : Start g ps p ((b.path enough s).step 0).src ∧ (condition ps p).Met (b.path enough s).Often := by
  have value := b.node_value enough s
  refine ⟨⟨b.initial, fun f hf part => (value 0 f.1 part).trans (s f hf), b.state 1, b.step 0, fun f hf plain => (b.value_holds plain 0).trans (s f hf)⟩,
    met_condition.2 ⟨fun f hf n => ?_, fun x hx hs => ?_⟩⟩
  · have hf : f ∈ ps.all := List.mem_append_left _ hf
    obtain ⟨m, hm, x⟩ := often_trueBits b.trace f n
    exact ⟨m, hm, (hasMark_same (value m) hf (enough.below f hf)).2 x⟩
  · have eval : ∀ a : Formula, a.covered ps.all → ∀ n, (a.eval (b.trace n) (b.node ps n).value ↔ a.holds b.trace n) :=
      fun a ha n => (eval_same (value n) a ha).trans (eval_trueBits b.trace n a)
    exact (holds_demand (fun a ha => by simp [Path.Often, Behavior.path, HasMark, eval a ha]) (fun a ha => by simp [Path.Often, Behavior.path, HasMark, eval a ha])
      x.1 (enough.ofMarks hx hs) x.2).2 (s x hx)
end

/-! ## Lemma 3: from a path to a behavior -/

section
variable {g : Graph} {ps : Parts} (π : Path (Allowed g ps))

/-- The conditions that are true at each place of a path. -/
def Path.trace (n c : Nat) : Prop := g.cond (π.step n).src.state (π.step (n + 1)).src.state c

theorem Path.fits (n) {f} (hf : f ∈ ps.all) : Fits (π.trace n) (π.step n).src.value (π.step (n + 1)).src.value f := by
  have h := (π.inside n).2.1 f hf
  rwa [π.next n] at h

theorem Path.hasMark (n) (i) : (π.step n).marks i ↔ HasMark (π.trace n) (π.step n).src.value i := by
  have h := (π.inside n).2.2
  rw [h, π.next n]; exact Iff.rfl

variable {p : Problem} (enough : ps.Enough p) (often : ∀ f ∈ ps.free, π.Often (.part f))
include often

/-- Each step has the mark of each fixed part, so all parts have their marks infinitely often. -/
theorem Path.often_all {f} (hf : f ∈ ps.all) : π.Often (.part f) := by
  by_cases h : f ∈ ps.free
  · exact often f h
  · intro n
    refine ⟨n, Nat.le_refl n, (π.hasMark n _).2 ?_⟩
    have : (π.step n).src.value f ↔ f.isAlways = true := by simp [Node.value, List.idxOf_lt_length_iff, h, (List.mem_append.1 hf).resolve_left h]
    cases f <;> simp_all [HasMark, isAlways]

include enough

/-- **Lemma 3.** If each mark occurs infinitely often on a path, every bit is true exactly where its part is true. More generally, `eval` gives the value of each formula that is covered. -/
theorem Path.eval_right (f : Formula) (hf : f.covered ps.all) (n) : f.eval (π.trace n) (π.step n).src.value ↔ f.holds π.trace n := by
  induction f using Formula.ind generalizing n with
  | cond => simp
  | not a ih => simp [ih (by simpa [covered] using hf)]
  | and as ih =>
    simp only [covered, List.all_eq_true] at hf
    simp only [eval_and, holds_and]; exact forall₂_congr fun a ha => ih a ha (hf a ha) n
  | or as ih =>
    simp only [covered, List.all_eq_true] at hf
    simp only [eval_or, holds_or]; exact exists_congr fun a => and_congr_right fun ha => ih a ha (hf a ha) n
  | always a ih =>
    have hf : always a ∈ ps.all := by simpa [covered] using hf
    have ih := ih (enough.below _ hf)
    have fits := fun n => π.fits n hf
    simp only [Fits, ih] at fits
    simp only [eval_always, holds_always]
    constructor
    · intro h m hm
      have stay : (π.step m).src.value (always a) := by
        induction hm with
        | refl => exact h
        | step _ ih => exact ((fits _).1 ih).2
      exact ((fits m).1 stay).1
    · intro h
      apply Classical.byContradiction; intro no
      obtain ⟨m, hm, x⟩ := π.often_all often hf n
      simp only [π.hasMark, HasMark, ih] at x
      have stay : ¬ (π.step m).src.value (always a) := by
        clear x
        induction hm with
        | refl => exact no
        | @step m hm ih => exact fun x => ih ((fits _).2 ⟨h m hm, x⟩)
      exact x.elim (fun x => x (h m hm)) stay
  | eventually a ih =>
    have hf : eventually a ∈ ps.all := by simpa [covered] using hf
    have ih := ih (enough.below _ hf)
    have fits := fun n => π.fits n hf
    simp only [Fits, ih] at fits
    simp only [eval_eventually, holds_eventually]
    constructor
    · intro h
      apply Classical.byContradiction; intro no
      obtain ⟨m, hm, x⟩ := π.often_all often hf n
      simp only [π.hasMark, HasMark, ih] at x
      have stay : (π.step m).src.value (eventually a) := by
        clear x
        induction hm with
        | refl => exact h
        | @step m hm ih => exact ((fits _).1 ih).resolve_left fun x => no ⟨m, hm, x⟩
      exact x.elim (fun x => no ⟨m, hm, x⟩) fun x => x stay
    · intro ⟨m, hm, x⟩
      apply Classical.byContradiction; intro no
      have stay : ¬ (π.step m).src.value (eventually a) := by
        clear x
        induction hm with
        | refl => exact no
        | step _ ih => exact fun x => ih ((fits _).2 (.inr x))
      exact stay ((fits m).2 (.inl x))

/-- A formula made of marks has a value if and only if its demand is true. -/
theorem Path.demand_right (f : Formula) (hf : f.ofMarks (covered ps.all)) (v) : (demand f v).holds π.Often ↔ (f.holds π.trace 0 ↔ v = true) :=
  holds_demand (fun a ha => by simp [Path.Often, π.hasMark, HasMark, π.eval_right enough often a ha])
    (fun a ha => by simp [Path.Often, π.hasMark, HasMark, π.eval_right enough often a ha]) f hf v

end

/-- The conditions outside of all temporal operators have the same value for all steps from an initial state. -/
def FirstKnown (g : Graph) (p : Problem) : Prop :=
  ∀ f ∈ p, f.1.plain → ∀ s t t', g.initial s → g.step s t → g.step s t' → (g.value f.1 s t ↔ g.value f.1 s t')

/-- The behavior of a path from a start. -/
def Path.behavior {g : Graph} {ps : Parts} (π : Path (Allowed g ps)) (h : g.initial (π.step 0).src.state) : Behavior g where
  state n := (π.step n).src.state
  initial := h
  step n := by have := (π.inside n).1; rwa [π.next n] at this

/-- **Theorem 1**, from right to left. -/
theorem solution_of_path {g : Graph} {ps : Parts} {p : Problem} (enough : ps.Enough p) (first : FirstKnown g p)
    (π : Path (Allowed g ps)) (start : Start g ps p (π.step 0).src) (met : (condition ps p).Met π.Often) :
    p.Solved (π.behavior start.1).trace := by
  obtain ⟨often, demands⟩ := met_condition.1 met
  obtain ⟨initial, parts, t, step, plains⟩ := start
  intro f hf
  have value : f.1 ∈ ps.all → (f.1.holds (π.behavior initial).trace 0 ↔ f.2 = true) := by
    intro h
    refine .trans (.symm ?_) (parts f hf h)
    have isPart : f.1.isPart := (List.mem_append.1 h).elim (enough.part _) fun h => (enough.fixable _ h).1
    refine .trans ?_ (π.eval_right enough often f.1 (by cases e : f.1 <;> simp_all [covered, Formula.isPart]) 0)
    cases e : f.1 <;> simp_all [Formula.isPart]
  by_cases part : f.1 ∈ ps.all
  · exact value part
  by_cases plain : f.1.plain
  · refine ((π.behavior initial).value_holds plain 0).symm.trans (.trans ?_ (plains f hf plain))
    exact first f hf plain _ _ _ initial ((π.behavior initial).step 0) step
  · exact (π.demand_right enough often f.1 (enough.ofMarks hf ⟨plain, part⟩) f.2).1 (demands f hf ⟨plain, part⟩)

/-- **Theorem 1.** A problem has a solution if and only if there is an infinite path of nodes from some start that meets the condition of the problem. -/
theorem solution_iff_path {g : Graph} {ps : Parts} {p : Problem} (enough : ps.Enough p) (first : FirstKnown g p) :
    (∃ b : Behavior g, p.Solved b.trace) ↔ ∃ π : Path (Allowed g ps), Start g ps p (π.step 0).src ∧ (condition ps p).Met π.Often :=
  ⟨fun ⟨b, s⟩ => ⟨_, path_of_solution b enough s⟩,
    fun ⟨π, start, met⟩ => ⟨π.behavior start.1, solution_of_path enough first π start met⟩⟩

end Goint
