import Goint.Nodes

/-!
# The checker of a proof, as a program

This is the section "The checks" of docs/temporal.md, with Theorem 4. The program is as simple as possible, since it is only there to be compared with the checker of goint. It refuses some steps only because that one does, and the proofs do not need these tests. The numbers of the points are those of the document.
-/

namespace Goint

open Formula

/-! ## Graphs -/

/-- A graph as data. The states and the kinds of steps are numbers. -/
structure Finite where
  initial : List Nat
  /-- The kind of the step that stays, for each state. -/
  stay : Array Nat
  /-- The steps from each state: the next state, and the kind. Only the first one to a state counts, and none to the same state, since `stay` has that one. -/
  next : Array (List (Nat × Nat))
  /-- The conditions that are true for each kind. -/
  conds : Array (List Nat)

namespace Finite
variable (g : Finite)

def kind (s t : Nat) : Nat := if t = s then g.stay.getD s 0 else ((g.next.getD s []).lookup t).getD 0

/-- The states after a state. -/
def after (s : Nat) : List Nat := s :: (g.next.getD s []).map (·.1)

@[reducible] def graph : Graph where
  State := Nat
  initial s := s ∈ g.initial
  step s t := t ∈ g.after s
  stay _ := List.mem_cons_self
  cond s t c := c ∈ g.conds.getD (g.kind s t) []

end Finite

/-! ## Values that a program can work out -/

def Formula.test (cond : Nat → Bool) (bit : Formula → Bool) : Formula → Bool
  | .cond c => cond c
  | not a => !a.test cond bit
  | and as => as.all fun a => a.test cond bit
  | or as => as.any fun a => a.test cond bit
  | always a => bit (always a)
  | eventually a => bit (eventually a)

theorem test_iff (cond : Nat → Prop) (bit : Formula → Prop) [DecidablePred cond] [DecidablePred bit] (f : Formula) :
    f.test (fun c => decide (cond c)) (fun a => decide (bit a)) ↔ f.eval cond bit := by
  induction f using ind with
  | not a ih => simp [test, ← ih]
  | and as ih => simp only [test, List.all_eq_true, eval_and]; exact forall₂_congr ih
  | or as ih => simp only [test, List.any_eq_true, eval_or]; exact exists_congr fun a => and_congr_right fun ha => ih a ha
  | _ => simp [test]

section
variable (cond : Nat → Prop) (now next : Formula → Prop) [DecidablePred cond] [DecidablePred now] [DecidablePred next]

instance : DecidablePred (Formula.eval cond now) := fun f => decidable_of_iff _ (test_iff cond now f)

instance : DecidablePred (Fits cond now next) := fun f => by unfold Fits; split <;> infer_instance

instance : DecidablePred (HasMark cond now) := fun i => by unfold HasMark; split <;> infer_instance
end

instance {g : Graph} {ps : Parts} (x : Node g ps) : DecidablePred x.value := fun f => by unfold Node.value; infer_instance

instance (g : Finite) (f : Formula) (s t : Nat) : Decidable (g.graph.value f s t) := by unfold Graph.value; infer_instance

/-! ## What a proof must show -/

/-- No behavior that matters solves the problem. -/
def Unsolved (g : Graph) (p : Problem) (notes : List Problem) : Prop := ∀ b : Behavior g, p.Solved b.trace → ¬ Matters notes b.trace

/-- A step between two nodes, which have numbers, with its marks. -/
structure Edge where
  src : Nat
  dst : Nat
  marks : List Mark

/-- The steps of a list. -/
def among (edges : List Edge) : Step Nat Mark → Prop := fun s => ∃ e ∈ edges, s = ⟨e.src, e.dst, (· ∈ e.marks)⟩

/-- The steps between some nodes, and a condition. -/
structure Inside where
  nodes : List Nat
  edges : List Edge
  /-- All marks, and those of the free parts, which must occur infinitely often. -/
  marks : List Mark
  free : List Formula
  /-- The other demands. -/
  wants : Problem
  notes : List Problem

def Inside.condition (i : Inside) : Condition Mark := conditionOf i.free i.wants

/-- One thing that a proof must show. -/
inductive Goal where
  | problem (p : Problem) (notes : List Problem)
  | inside (i : Inside)

/-- What a goal says. -/
def Goal.True (g : Graph) : Goal → Prop
  | problem p notes => Unsolved g p notes
  | inside i => NoWitness (among i.edges) i.condition (i.notes.map (conditionOf []))

/-- A step of a proof, as in internal/temporal/proof.go. -/
inductive ProofStep where
  | never
  | either (on : Formula)
  | steady (on : Formula)
  | settle
  | paths (parts : Parts) (often : List Formula) (number : Array Nat)
  | avoid (marks : List Nat) (number : Array Nat)
  | choose (on : Formula)

/-! ## The rules for a problem -/

/-- The problem is done without nodes: a formula cannot have its value, or should have both, or the problem has all formulas of a note. -/
def done (p : Problem) (notes : List Problem) : Bool :=
  p.any (fun x => x.1 = const !x.2 || (x.1, !x.2) ∈ p) || notes.any fun note => note.all (· ∈ p)

theorem done_right {g : Graph} (h : done p notes) : Unsolved g p notes := by
  simp only [done, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro b s
  rcases h with ⟨x, hx, h | h⟩ | ⟨note, hn, sub⟩
  · have := s x hx; rw [Want.holds, h] at this; cases e : x.2 <;> simp [e] at this
  · have := s x hx; have := s _ h; cases e : x.2 <;> simp_all [Want.holds]
  · exact fun m => m note hn fun x hx => s x (sub x hx)

/-- The parts of a formula, one of which must have the value: the cases of the rule "either". -/
def cases : Want → Option (List Formula)
  | (.or as, true) | (.and as, false) => some as
  | (.eventually (.or as), true) => some (as.map mkEventually)
  | (.always (.and as), false) => some (as.map mkAlways)
  | _ => none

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

/-- `f a before` for each element a of a list and all that are before it. -/
def eachAfter (f : List α → α → β) : List α → List α → List β
  | _, [] => []
  | before, a :: as => f before a :: eachAfter f (before ++ [a]) as

theorem mem_eachAfter {f : List α → α → β} (l) {start before a after} (e : l = before ++ a :: after) : f (start ++ before) a ∈ eachAfter f start l := by
  subst e
  induction before generalizing start with
  | nil => simp [eachAfter]
  | cons b before ih => have := ih (start := start ++ [b]); simp_all [eachAfter]

/-- The problem that a part of a formula has the value v. -/
def wantsOf (v : Bool) (a : Formula) : Problem := (split a v).eraseDups

theorem solved_eraseDups {p : Problem} {w} : Problem.Solved p.eraseDups w ↔ p.Solved w := by simp [Problem.Solved]

theorem solved_wantsOf (v a w) : (wantsOf v a).Solved w ↔ (a.holds w 0 ↔ v = true) := solved_eraseDups.trans (solved_split a v w)

/-- The rule "either". If the rest of the problem demands all that one of the parts does, the rest alone is left. -/
def either (p : Problem) (notes : List Problem) (w : Want) : Option (List Goal) := do
  let parts ← cases w
  let rest := p.filter (· ≠ w)
  if parts.any fun a => (wantsOf w.2 a).all (· ∈ rest) then
    some [.problem rest notes]
  else
    some (eachAfter (fun before a => .problem (rest ++ wantsOf w.2 a).eraseDups (notes ++ before.map (wantsOf w.2))) [] parts)

theorem either_right {g : Graph} (hw : w ∈ p) (h : either p notes w = some left) (all : ∀ x ∈ left, x.True g) : Unsolved g p notes := by
  simp only [either, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨parts, hc, h⟩ := h
  intro b s
  have rest : Problem.Solved (p.filter (· ≠ w)) b.trace := fun x hx => s x (List.mem_filter.1 hx).1
  split at h <;> simp only [Option.some.injEq] at h <;> subst h
  · exact all _ (List.mem_singleton.2 rfl) b rest
  · intro m
    obtain ⟨before, a, after, e, ha, no⟩ := first (cases_right hc (s w hw))
    refine all _ (mem_eachAfter _ e) b (solved_eraseDups.2 (solved_append.2 ⟨rest, (solved_wantsOf w.2 a _).2 ha⟩)) fun note hn => ?_
    cases List.mem_append.1 hn with
    | inl hn => exact m note hn
    | inr hn =>
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hn
      exact fun x => no a' ha' ((solved_wantsOf w.2 a' _).1 x)

/-- The rule "steady". The document takes the largest steady formula directly below an operator, but any one is right. -/
def steadyCases (p : Problem) (notes : List Problem) (f : Formula) : List Goal :=
  [true, false].map fun v => .problem (flatten ((f, v) :: p.map fun x => (x.1.replace f v, x.2))).eraseDups notes

theorem steadyCases_right {g : Graph} (hf : f.steady) (all : ∀ x ∈ steadyCases p notes f, x.True g) : Unsolved g p notes := by
  intro b s
  -- The value of f in this behavior.
  obtain ⟨v, hv⟩ : ∃ v : Bool, f.holds b.trace 0 ↔ v = true := by
    by_cases x : f.holds b.trace 0
    · exact ⟨true, by simpa using x⟩
    · exact ⟨false, by simpa using x⟩
  refine all _ (List.mem_map.2 ⟨v, by cases v <;> simp, rfl⟩) b (solved_eraseDups.2 ((solved_flatten _ _).2 (solved_cons.2 ⟨hv, fun x hx => ?_⟩)))
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact (holds_replace (fun n => (steady_same hf _ n 0).trans hv) y.1 0).trans (s y hy)

/-! ## The rule "settle" -/

namespace Finite
variable (g : Finite)

def states : List Nat := List.range g.next.size

/-- There is nothing to test for a number that is no state, since it has only the step that stays. -/
def neverComes (c : Formula) : Bool :=
  g.states.all fun s => (g.after s).all fun t => (g.graph.value c s t ↔ g.graph.value c s s) && (g.after t).all fun u => g.graph.value c t u → g.graph.value c s t

def neverGoes (c : Formula) : Bool := g.neverComes (.not c)

theorem after_other {s : Nat} (h : s ∉ g.states) : g.after s = [s] := by
  have : g.next.size ≤ s := by simpa [states] using h
  simp [after, Array.getD, Nat.not_lt.2 this]

theorem neverComes_right (h : g.neverComes c) : g.graph.NeverComes c := by
  simp only [neverComes, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · intro s t t' ht ht'
    by_cases hs : s ∈ g.states
    · exact (h s hs t ht).1.trans (h s hs t' ht').1.symm
    · simp only [g.after_other hs, List.mem_singleton] at ht ht'; rw [ht, ht']
  · intro s t u ht hu
    by_cases hs : s ∈ g.states
    · exact (h s hs t ht).2 u hu
    · simp only [g.after_other hs, List.mem_singleton] at ht; subst ht
      simp only [g.after_other hs, List.mem_singleton] at hu; rw [hu]; exact id

theorem neverGoes_right (h : g.neverGoes c) : g.graph.NeverGoes c := by
  have ⟨about, never⟩ := g.neverComes_right h
  simp only [Graph.AboutState, Graph.value, eval_not] at about never
  exact ⟨fun s t t' ht ht' => Decidable.not_iff_not.1 (about s t t' ht ht'), fun s t u ht hu x => Decidable.of_not_not fun no => never s t u ht hu no x⟩

/-- A steady formula that always has the same value, if there is one. `asked` are the formulas about which the checker may ask the graph. -/
def settled (asked : List Formula) (f : Formula) : Option Formula :=
  if f.steady then some f
  else if f.plain then
    if f ∈ asked && g.neverComes f && g.neverGoes f then some (mkAlways (mkEventually f)) else none
  else match f with
    | .cond _ => none
    | .not a => (settled asked a).map mkNot
    | .and as => (as.mapM fun a => settled asked a).map mkAnd
    | .or as => (as.mapM fun a => settled asked a).map mkOr
    | .always a => if a ∈ asked && a.plain && g.neverComes a then some (mkEventually (.always a)) else none
    | .eventually a => if a ∈ asked && a.plain && g.neverGoes a then some (mkAlways (.eventually a)) else none

theorem mapM_right {f : α → Option β} {as : List α} {bs} (h : as.mapM f = some bs) :
    (∀ b ∈ bs, ∃ a ∈ as, f a = some b) ∧ ∀ a ∈ as, ∃ b ∈ bs, f a = some b := by
  induction as generalizing bs with
  | nil => simp at h; simp [h]
  | cons a as ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    have ih := ih hbs
    simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    exact ⟨⟨.inl hb, fun b hb => .inr (ih.1 b hb)⟩, .inl hb, fun a ha => .inr (ih.2 a ha)⟩

theorem settled_right {asked : List Formula} (b : Behavior g.graph) (f : Formula) {f'} (h : g.settled asked f = some f') (n) : f'.holds b.trace n ↔ f.holds b.trace n := by
  induction f using ind generalizing f' n with | _ => ?_
  all_goals
    unfold settled at h
    split at h
    · simp only [Option.some.injEq] at h; rw [h]
    split at h
    next hp =>
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next x =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at x
        rw [Formula.settled b hp n (g.neverComes_right x.1.2) (g.neverGoes_right x.2), ← h]; simp
    simp only [reduceCtorEq, Option.map_eq_some_iff] at h
  case not ih _ _ => obtain ⟨a', ha, rfl⟩ := h; simp [ih ha]
  case and ih _ _ =>
    obtain ⟨bs, ha, rfl⟩ := h
    simp only [holds_mkAnd, holds_and]
    exact ⟨fun h a ha' => let ⟨b, hb, e⟩ := (mapM_right ha).2 a ha'; (ih a ha' e n).1 (h b hb),
      fun h b hb => let ⟨a, ha', e⟩ := (mapM_right ha).1 b hb; (ih a ha' e n).2 (h a ha')⟩
  case or ih _ _ =>
    obtain ⟨bs, ha, rfl⟩ := h
    simp only [holds_mkOr, holds_or]
    exact ⟨fun ⟨b, hb, h⟩ => let ⟨a, ha', e⟩ := (mapM_right ha).1 b hb; ⟨a, ha', (ih a ha' e n).1 h⟩,
      fun ⟨a, ha', h⟩ => let ⟨b, hb, e⟩ := (mapM_right ha).2 a ha'; ⟨b, hb, (ih a ha' e n).2 h⟩⟩
  case always =>
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next x =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at x
      rw [always_settled b x.1.2 n (g.neverComes_right x.2), ← h]; simp
  case eventually =>
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next x =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at x
      rw [eventually_settled b x.1.2 n (g.neverGoes_right x.2), ← h]; simp

/-- The rule "settle" is for these: an `or` or `eventually` that should be true, and an `and` or `always` that should be false. -/
def hasCases : Want → Bool
  | (.or _, true) | (.eventually _, true) | (.and _, false) | (.always _, false) => true
  | _ => false

def settle (asked : List Formula) (p : Problem) (notes : List Problem) : Goal :=
  .problem (flatten (p.map fun x => (if hasCases x && !x.1.plain then (g.settled asked x.1).getD x.1 else x.1, x.2))).eraseDups notes

theorem settle_right (left : (g.settle asked p notes).True g.graph) : Unsolved g.graph p notes := by
  intro b s
  refine left b (solved_eraseDups.2 ((solved_flatten _ _).2 fun x hx => ?_))
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  refine Iff.trans ?_ (s y hy)
  dsimp only
  split
  · cases e : g.settled asked y.1 with
    | none => exact Iff.rfl
    | some f => exact g.settled_right b y.1 e 0
  · exact Iff.rfl

end Finite

/-- The formulas in a formula, with itself. -/
def Formula.subs : Formula → List Formula
  | .cond c => [.cond c]
  | .not a => .not a :: a.subs
  | .and as => .and as :: as.flatMap fun a => a.subs
  | .or as => .or as :: as.flatMap fun a => a.subs
  | .always a => .always a :: a.subs
  | .eventually a => .eventually a :: a.subs

def Formula.args : Formula → List Formula
  | .cond _ => []
  | .not a | .always a | .eventually a => [a]
  | .and as | .or as => as

/-- The formulas about which the checker asks the graph: those of the property that have no temporal operator and are directly below one, or next to a formula with one. -/
def Formula.asked (property : Formula) : List Formula :=
  let all := (property.subs.flatMap fun f => f.simplify.subs).eraseDups
  ((all.filter (!·.plain)).flatMap fun f => f.args.filter (·.plain)).eraseDups

/-! ## The rules for nodes -/

/-- All steps have the mark i, or none has it, or the condition has this demand. -/
def known (edges : List Edge) (φ : Condition Mark) (i : Mark) (v : Bool) : Bool :=
  φ.any (fun | .mark j w => j = i && w = v | _ => false) || edges.all fun e => decide (i ∈ e.marks) = v

theorem known_of_test (h : known edges φ i v) : Known (among edges) φ i v := by
  simp only [known, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, hd, h⟩ | h
  · split at h
    next => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact .demand (h.1 ▸ h.2 ▸ hd)
    next => simp at h
  · cases v with
    | true => exact .all fun s ⟨e, he, x⟩ => by subst x; simpa using h e he
    | false => exact .none fun s ⟨e, he, x⟩ => by subst x; simpa using h e he

def isFalse (edges : List Edge) (φ : Condition Mark) : Demand Mark → Bool
  | .mark i v => known edges φ i !v
  | .and ds => ds.any fun d => isFalse edges φ d
  | .or ds => ds.all fun d => isFalse edges φ d

theorem isFalse_right {d : Demand Mark} (h : isFalse edges φ d) : IsFalse (among edges) φ d := by
  induction d using Demand.ind with
  | mark => exact .mark (known_of_test (by simpa [isFalse] using h))
  | and ds ih => simp only [isFalse, List.any_eq_true] at h; obtain ⟨d, hd, h⟩ := h; exact .and hd (ih d hd h)
  | or ds ih => simp only [isFalse, List.all_eq_true] at h; exact .or fun d hd => ih d hd (h d hd)

/-- The steps rule out a condition. -/
def rulesOut (marks : List Mark) (edges : List Edge) (φ : Condition Mark) : Bool :=
  marks.any (fun i => known edges φ i true && known edges φ i false) || φ.any (isFalse edges φ)

theorem rulesOut_right (h : rulesOut marks edges φ) : RulesOut (among edges) φ := by
  simp only [rulesOut, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  exact h.imp (fun ⟨i, _, t, f⟩ => ⟨i, known_of_test t, known_of_test f⟩) fun ⟨d, hd, h⟩ => ⟨d, hd, isFalse_right h⟩

namespace Inside

/-- The steps between the nodes with the number n. -/
def between (i : Inside) (number : Nat → Nat) (n : Nat) : Inside :=
  { i with nodes := i.nodes.filter (number · = n), edges := i.edges.filter fun e => number e.src = n && number e.dst = n }

/-- The rule "order", with "marks" for each number. So this is point 4 for steps to a higher number, and the beginning of point 5. -/
def order (i : Inside) (number : Nat → Nat) : Option (List Goal) :=
  if i.edges.all fun e => number e.dst ≤ number e.src then
    let numbers := (i.edges.map (number ·.src)).eraseDups.mergeSort
    some (((numbers.map (i.between number)).filter fun i => !i.edges.isEmpty && !rulesOut i.marks i.edges i.condition).map .inside)
  else none

theorem order_right {g : Graph} {i : Inside} (h : i.order number = some left) (all : ∀ x ∈ left, x.True g) : (Goal.inside i).True g := by
  simp only [order, Option.ite_none_right_eq_some, Option.some.injEq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨down, rfl⟩ := h
  refine .order number (fun s ⟨e, he, x⟩ => by subst x; exact down e he) fun n ⟨s, ⟨e, he, x⟩, src, dst⟩ => ?_
  subst x
  have same : (fun s => among i.edges s ∧ number s.src = n ∧ number s.dst = n) = among (i.between number n).edges := by
    funext s; apply propext
    simp only [among, between, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨e, he, x⟩, h⟩ => ⟨e, ⟨he, by subst x; exact h⟩, x⟩, fun ⟨e, ⟨he, h⟩, x⟩ => ⟨⟨e, he, x⟩, by subst x; exact h⟩⟩
  rw [same]
  by_cases out : rulesOut i.marks (i.between number n).edges i.condition
  · exact .marks (rulesOut_right out)
  · refine all _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map.2 ⟨n, ?_, rfl⟩, ?_⟩))
    · simpa using ⟨e, he, src⟩
    · have : e ∈ (i.between number n).edges := by simpa [between] using ⟨he, src, dst⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      exact ⟨List.ne_nil_of_mem this, by simpa [between, Inside.condition] using out⟩

/-- The rule "avoid", and then "order". `marks` are places in the list of all marks, and `number` has the new numbers of the nodes in their order. -/
def avoid (i : Inside) (marks : List Nat) (number : Array Nat) : Option (List Goal) :=
  let H := marks.filterMap (i.marks[·]?)
  if H ≠ [] && marks.all (· < i.marks.length) && H.all (fun j => rulesOut i.marks i.edges (.mark j true :: i.condition)) &&
      number.size = i.nodes.length && number.all (fun n => 0 < n && n ≤ number.size) then
    order { i with edges := i.edges.filter fun e => H.all (· ∉ e.marks) } fun v => (i.nodes.zip number.toList).lookup v |>.getD 0
  else none

theorem avoid_right {g : Graph} {i : Inside} {marks : List Nat} (h : i.avoid marks number = some left) (all : ∀ x ∈ left, x.True g) : (Goal.inside i).True g := by
  simp only [avoid, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, out⟩, _⟩, _⟩, h⟩ := h
  have := order_right h all
  refine .avoid _ (fun j hj => rulesOut_right (List.all_eq_true.1 out j hj)) ?_
  refine Eq.mp ?_ this
  simp only [Goal.True, Inside.condition]
  congr 1
  funext s; apply propext
  simp only [among, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨e, ⟨he, h⟩, x⟩ => ⟨⟨e, he, x⟩, by subst x; exact h⟩, fun ⟨⟨e, he, x⟩, h⟩ => ⟨e, ⟨he, by subst x; exact h⟩, x⟩⟩

/-- The parts of a demand for the rule "choose". -/
def parts : Want → Option (List Formula)
  | (.or as, true) | (.and as, false) => some as
  | _ => none

/-- The rule "choose", with "marks" and "elsewhere" for each part. -/
def choose (i : Inside) (w : Want) : Option (List Goal) := do
  let parts ← parts w
  let new := eachAfter (fun before a => { i with wants := i.wants.erase w ++ wantsOf w.2 a, notes := i.notes ++ before.map (wantsOf w.2) }) [] parts
  some ((new.filter fun i => !rulesOut i.marks i.edges i.condition && !i.notes.any fun note => note.all (· ∈ i.wants)).map .inside)

theorem met_wantsOf {a : Formula} {v often} : Condition.Met (conditionOf [] (wantsOf v a)) often ↔ (demand a v).holds often := by
  rw [met_conditionOf]; simpa [wantsOf] using met_split_wants a v often

theorem choose_right {g : Graph} {i : Inside} (hw : w ∈ i.wants) (h : i.choose w = some left) (all : ∀ x ∈ left, x.True g) : (Goal.inside i).True g := by
  simp only [choose, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ps, hp, rfl⟩ := h
  refine .choose (parts := ps) (new := fun a => conditionOf i.free (i.wants.erase w ++ wantsOf w.2 a)) (part := fun a => conditionOf [] (wantsOf w.2 a))
    (fun often met => ?_) (fun a often met ha => ?_) fun before a after e => ?_
  · have := (met_conditionOf.1 met).2 w hw
    unfold Inside.parts at hp
    split at hp <;> simp only [Option.some.injEq, reduceCtorEq] at hp
    all_goals
      subst hp
      simp only [demand, Demand.holds_or] at this
      obtain ⟨d, hd, x⟩ := this
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      exact ⟨a, ha, met_wantsOf.2 x⟩
  · have met := met_conditionOf.1 met
    refine met_conditionOf.2 ⟨met.1, fun x hx => ?_⟩
    exact (List.mem_append.1 hx).elim (fun hx => met.2 x (List.mem_of_mem_erase hx)) ((met_conditionOf.1 ha).2 x)
  · let i' : Inside := { i with wants := i.wants.erase w ++ wantsOf w.2 a, notes := i.notes ++ before.map (wantsOf w.2) }
    suffices (Goal.inside i').True g by simpa [Goal.True, i', Function.comp_def, Inside.condition] using this
    by_cases out : rulesOut i'.marks i'.edges i'.condition
    · exact .marks (rulesOut_right out)
    by_cases note : i'.notes.any fun note => note.all (· ∈ i'.wants)
    · simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at note
      obtain ⟨note, hn, sub⟩ := note
      exact .elsewhere (List.mem_map_of_mem hn) fun often met => met_conditionOf.2 ⟨by simp, fun x hx => (met_conditionOf.1 met).2 x (sub x hx)⟩
    · exact all _ (List.mem_map_of_mem (List.mem_filter.2 ⟨mem_eachAfter _ e, by simpa using ⟨by simpa using out, by simpa using note⟩⟩))

end Inside

/-! ## From a problem to its nodes -/

/-- All ways to set k bits. -/
def allBits : (k : Nat) → List (Fin k → Bool)
  | 0 => [nofun]
  | k + 1 => (allBits k).flatMap fun bits => [false, true].map fun b => Fin.cases b bits

theorem mem_allBits : ∀ {k} (bits : Fin k → Bool), bits ∈ allBits k
  | 0, _ => List.mem_singleton.2 (funext nofun)
  | k + 1, bits => by
    refine List.mem_flatMap.2 ⟨fun i => bits i.succ, mem_allBits _, List.mem_map.2 ⟨bits 0, by cases bits 0 <;> simp, ?_⟩⟩
    funext i; cases i using Fin.cases <;> rfl

section
variable (g : Finite) (ps : Parts)

/-- The number of a node: the state, and then the bits. -/
def Node.code {g : Finite} {ps : Parts} (x : Node g.graph ps) : Nat :=
  x.state * 2 ^ ps.free.length + ((List.finRange ps.free.length).map fun i => if x.bit i then 2 ^ i.val else 0).sum

/-- The nodes with a state. -/
def nodesOf (s : Nat) : List (Node g.graph ps) := (allBits ps.free.length).map fun bits => ⟨s, bits⟩

theorem mem_nodesOf (x : Node g.graph ps) : x ∈ nodesOf g ps x.state := List.mem_map.2 ⟨x.bit, mem_allBits _, rfl⟩

/-- The conditions of a step between two nodes. -/
def condsOf (x y : Node g.graph ps) : Nat → Prop := g.graph.cond x.state y.state

instance (x y : Node g.graph ps) : DecidablePred (condsOf g ps x y) := fun c => inferInstanceAs (Decidable (c ∈ _))

/-- The allowed steps from a node lead to these. -/
def allowed (x : Node g.graph ps) : List (Node g.graph ps) :=
  ((g.after x.state).flatMap (nodesOf g ps)).filter fun y => ∀ f ∈ ps.all, Fits (condsOf g ps x y) x.value y.value f

def edge (marks : List Mark) (x y : Node g.graph ps) : Edge := ⟨x.code, y.code, marks.filter fun i => HasMark (condsOf g ps x y) x.value i⟩

/-- Point 2, and that the marks of the steady formulas are in the list. -/
def enough (p : Problem) (often : List Formula) : Bool :=
  ps.all.eraseDups = ps.all &&
  ps.all.all (·.isPart) &&
  ps.fixed.all (fun f => (f, f.isAlways) ∈ p) &&
  ps.all.all (fun f => f.inner.covered ps.all) &&
  often.all (fun f => f.steady && f.isPart && f.inner.inner.covered ps.all) &&
  p.all (fun x => x.1.plain || x.1 ∈ ps.all || x.1.ofMarks (covered ps.all) && (demand x.1 x.2).marks.all (· ∈ often.map .often))

theorem enough_right {p : Problem} {often} (h : enough ps p often) :
    ps.Enough p ∧ ∀ x ∈ ps.rest p, ∀ i ∈ (demand x.1 x.2).marks, i ∈ often.map .often := by
  simp only [enough, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, part⟩, fixed⟩, below⟩, _⟩, known⟩ := h
  refine ⟨⟨fun f hf => part f (List.mem_append_left _ hf), fun f hf => ⟨part f (List.mem_append_right _ hf), fixed f hf⟩, below, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rcases known x hx with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h.1)
  · simp only [Parts.rest, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
    rcases known x hx.1 with (h | h) | h
    · simp [hx.2.1] at h
    · exact absurd h hx.2.2
    · exact h.2

/-- The node has the values that the problem demands at the first place. -/
def isStart (p : Problem) (x : Node g.graph ps) : Bool :=
  p.all (fun f => f.1 ∈ ps.all → (x.value f.1 ↔ f.2 = true)) && (g.after x.state).any fun t => p.all fun f => f.1.plain → (g.graph.value f.1 x.state t ↔ f.2 = true)

/-- A condition outside of all temporal operators must have the same value for all steps from an initial state. -/
def firstKnown (p : Problem) : Bool :=
  p.all fun f => f.1.plain → g.initial.all fun s => (g.after s).all fun t => g.graph.value f.1 s t ↔ g.graph.value f.1 s s

/-- The nodes with a number. 0 stands for a node that has none. -/
def numbered (number : Array Nat) : List (Node g.graph ps) := (g.states.flatMap (nodesOf g ps)).filter fun x => number.getD x.code 0 ≠ 0

/-- The allowed steps from these. -/
def stepsOf (number : Array Nat) : List (Node g.graph ps × Node g.graph ps) := (numbered g ps number).flatMap fun x => (allowed g ps x).map fun y => (x, y)

/-- The rule "nodes": points 2 to 4, and then "order" for all steps between nodes with a number. -/
def paths (p : Problem) (often : List Formula) (number : Array Nat) : Option (List Goal) :=
  let marks := ps.free.map .part ++ often.map .often
  if enough ps p often && firstKnown g p && number.size = g.next.size * 2 ^ ps.free.length && number.all (· ≤ number.size) &&
      g.initial.all (fun s => s ∈ g.states && (nodesOf g ps s).all fun x => isStart g ps p x → number.getD x.code 0 ≠ 0) &&
      (stepsOf g ps number).all (fun s => s.2.state ∈ g.states && number.getD s.2.code 0 ≠ 0) then
    Inside.order ⟨(numbered g ps number).map (·.code), (stepsOf g ps number).map fun s => edge g ps marks s.1 s.2, marks, ps.free, ps.rest p, []⟩ (number.getD · 0)
  else none

theorem paths_right {p : Problem} {often number} (h : paths g ps p often number = some left) (all : ∀ x ∈ left, x.True g.graph) (notes) : Unsolved g.graph p notes := by
  simp only [paths, Option.ite_none_right_eq_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨en, _⟩, _⟩, _⟩, starts⟩, numbered⟩, h⟩ := h
  obtain ⟨en, marks⟩ := enough_right ps en
  have none := Inside.order_right h all
  intro b s
  obtain ⟨start, met⟩ := path_of_solution b en s
  generalize b.path en s = π at start met
  have next : ∀ n, (π.step n).dst ∈ allowed g ps (π.step n).src := fun n =>
    List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, (π.inside n).1, mem_nodesOf g ps _⟩, decide_eq_true (π.inside n).2.1⟩
  -- The program has all steps from a node with a number.
  let hasNumber := fun x : Node g.graph ps => x.state ∈ g.states ∧ number.getD x.code 0 ≠ 0
  have mem : ∀ x, hasNumber x → ∀ y ∈ allowed g ps x, (x, y) ∈ stepsOf g ps number := fun x hx y hy =>
    List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, hx.1, mem_nodesOf g ps x⟩, decide_eq_true hx.2⟩, List.mem_map_of_mem hy⟩
  -- All nodes of the path have a number.
  have has : ∀ n, hasNumber (π.step n).src := by
    intro n; induction n with
    | zero =>
      have := starts _ start.1
      refine ⟨this.1, this.2 _ (mem_nodesOf g ps _) ?_⟩
      simp only [isStart, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact ⟨start.2.1, start.2.2⟩
    | succ n ih =>
      rw [← π.next n]
      exact numbered (_, _) (mem _ ih _ (next n))
  -- The same path, with numbers for nodes.
  let marks' := ps.free.map Mark.part ++ often.map .often
  let π' : Path (among ((stepsOf g ps number).map fun s => edge g ps marks' s.1 s.2)) := {
    step := fun n => ⟨(π.step n).src.code, (π.step n).dst.code, (· ∈ (edge g ps marks' (π.step n).src (π.step n).dst).marks)⟩
    inside := fun n => ⟨edge g ps marks' (π.step n).src (π.step n).dst, List.mem_map.2 ⟨(_, _), mem _ (has n) _ (next n), rfl⟩, rfl⟩
    next := fun n => by dsimp only; rw [π.next n] }
  have same : ∀ i ∈ marks', (π.Often i ↔ π'.Often i) := by
    intro i hi
    refine forall_congr' fun n => exists_congr fun m => and_congr_right fun _ => ?_
    have : (π.step m).marks i ↔ HasMark (condsOf g ps (π.step m).src (π.step m).dst) (π.step m).src.value i := by rw [(π.inside m).2.2]; exact Iff.rfl
    exact this.trans ⟨fun x => List.mem_filter.2 ⟨hi, decide_eq_true x⟩, fun x => of_decide_eq_true (List.mem_filter.1 x).2⟩
  obtain ⟨free, rest⟩ := met_conditionOf.1 met
  refine (none π' (met_conditionOf.2 ⟨fun f hf => ?_, fun x hx => ?_⟩) (by simp [Condition.Matters])).elim
  · exact (same _ (List.mem_append_left _ (List.mem_map_of_mem hf))).1 (free f hf)
  · exact (Demand.holds_same _ fun i hi => same i (List.mem_append_right _ (marks x hx i hi))).1 (rest x hx)

end

/-! ## The checker -/

/-- What is left to show after a step for a goal, if the step is right. `asked` are the formulas about which the checker may ask the graph. -/
def check (g : Finite) (asked : List Formula) : Goal → ProofStep → Option (List Goal)
  | .problem p notes, .never => if done p notes then some [] else none
  | .problem p notes, .either on => (p.find? (·.1 = on.simplify)).bind (either p notes)
  | .problem p notes, .steady on => if on.simplify.steady then some (steadyCases p notes on.simplify) else none
  | .problem p notes, .settle => some [g.settle asked p notes]
  | .problem p _, .paths parts often number => paths g ⟨parts.free.map simplify, parts.fixed.map simplify⟩ p (often.map simplify) number
  | .inside i, .avoid marks number => i.avoid marks number
  | .inside i, .choose on => (i.wants.find? (·.1 = on.simplify)).bind i.choose
  | _, _ => none

theorem check_right {g : Finite} {asked : List Formula} {goal : Goal} (h : check g asked goal step = some left) (all : ∀ x ∈ left, x.True g.graph) : goal.True g.graph := by
  unfold check at h
  split at h
  · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hd => exact done_right hd
  · obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
    exact either_right (List.mem_of_find?_eq_some hw) h all
  · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hf => subst h; exact steadyCases_right hf all
  · simp only [Option.some.injEq] at h; subst h; exact g.settle_right (all _ (List.mem_singleton.2 rfl))
  · exact paths_right g _ h all _
  · exact Inside.avoid_right h all
  · obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
    exact Inside.choose_right (List.mem_of_find?_eq_some hw) h all
  · simp at h

/-- Checks a proof. Each step is for the first goal, and what it leaves comes before the others. -/
def checkAll (g : Finite) (asked : List Formula) : List Goal → List ProofStep → Bool
  | [], [] => true
  | goal :: goals, step :: steps => match check g asked goal step with
    | some left => checkAll g asked (left ++ goals) steps
    | none => false
  | _, _ => false

/-- The first problem: the property is false. -/
def firstGoal (property : Formula) : Goal := .problem (split property.simplify false).eraseDups []

/-- The checker accepts a proof that a property holds. -/
def accepts (g : Finite) (property : Formula) (proof : List ProofStep) : Bool := checkAll g property.asked [firstGoal property] proof

theorem checkAll_right {g : Finite} {asked : List Formula} {goals} (h : checkAll g asked goals steps) : ∀ x ∈ goals, x.True g.graph := by
  induction steps generalizing goals with
  | nil => cases goals <;> simp_all [checkAll]
  | cons step steps ih =>
    cases goals with
    | nil => simp
    | cons goal goals =>
      simp only [checkAll] at h
      split at h
      next left e =>
        have := ih h
        simp only [List.mem_append] at this
        exact List.forall_mem_cons.2 ⟨check_right e fun x hx => this x (.inl hx), fun x hx => this x (.inr hx)⟩
      next => simp at h

/-- **Theorem 4.** If the checker accepts a proof, the property holds. -/
theorem property_holds {g : Finite} {property : Formula} {proof} (h : accepts g property proof) : Holds g.graph property := by
  intro b
  apply Classical.byContradiction; intro bad
  have := checkAll_right h _ (List.mem_singleton.2 rfl) b
  exact this (solved_eraseDups.2 ((solved_split _ _ _).2 (by simpa using bad))) (by simp [Matters])

end Goint
