import Goint.Model.Search

/-!
# Real code next to a model

Which calls a test makes, and what it says about the real code if it passes. The section "Testing real code" of docs/gointml.md explains it.
-/

namespace Goint.Model

/-! ## The calls that a test makes -/

/-- A call of an action that `Step` makes. -/
structure Call where
  name : String
  args : List (String × Value)
  /-- How the action ends. -/
  ends : List End

/-- The model allows the call. If it does not, the real code must refuse it. -/
def Call.allowed (c : Call) : Bool := !c.ends.isEmpty

/-- The calls that a statement makes, also those that are not possible. It does not look into the actions, and not into loops, which `Step` must not have for a test. -/
def Stmt.calls : Stmt → Store → List Call
  | seq a b, σ => a.calls σ ++ (a.run σ).flatMap fun | .next τ => b.calls τ | _ => []
  | ite c a b, σ =>
    match c.eval σ with
    | some (.bool true) => a.calls σ
    | some (.bool false) => b.calls σ
    | _ => []
  | any way rest, σ => way.calls σ ++ rest.calls σ
  | call name as body, σ =>
    match as.eval σ with
    | some args => [⟨name, args, body.run ⟨σ.state, args⟩⟩]
    | none => []
  | _, _ => []

/-- The calls that a test makes in a state. -/
def Model.calls (m : Model) (s : Value) : List Call := m.step.calls ⟨s, []⟩

/-! ## What a test shows -/

/-- Something that answers calls: a model whose actions do not choose, or real code. The answer is none if it refuses the call. -/
structure Machine (C R : Type) where
  State : Type
  call : State → C → State × Option R

variable {C R : Type}

/-- The real code does the same as the model for a call: it gives the same answer, and then looks like the state of the model again. -/
def Agree (model real : Machine C R) (same : real.State → model.State → Prop) (q : real.State) (s : model.State) (c : C) : Prop :=
  same (real.call q c).1 (model.call s c).1 ∧ (real.call q c).2 = (model.call s c).2

/-- The calls that the world can make one after the other, and where they lead. -/
inductive Run (m : Machine C R) (world : m.State → C → Prop) : m.State → List C → m.State → Prop where
  | nil {s} : Run m world s [] s
  | cons {s c cs t} : world s c → Run m world (m.call s c).1 cs t → Run m world s (c :: cs) t

theorem Run.append {m : Machine C R} {world : m.State → C → Prop} {s t : m.State} {cs : List C} {c : C} (h : Run m world s cs t) (hc : world t c) :
    Run m world s (cs ++ [c]) (m.call t c).1 := by
  induction h with
  | nil => exact .cons hc .nil
  | cons h _ ih => exact .cons h (ih hc)

def Machine.answers (m : Machine C R) : m.State → List C → List (Option R)
  | _, [] => []
  | s, c :: cs => (m.call s c).2 :: m.answers (m.call s c).1 cs

def Machine.after (m : Machine C R) : m.State → List C → m.State
  | s, [] => s
  | s, c :: cs => m.after (m.call s c).1 cs

/-- **Theorem 3.** `same` is what the test compares. It need not look at all of the state of the model. If the test has made each call in each state that the model can reach, each time in some state of the real code that looks the same, and has found no difference, then the real code gives the answers of the model for all calls that the world can make, however many, and looks like the model after them.

This needs `hidden`: states of the real code that look like the same state of the model do the same for a call. No test can show that. A `Machine` also gives one result for a call, so nothing in the real code may depend on chance or on a clock. -/
theorem tested {model real : Machine C R} {same : real.State → model.State → Prop} {world : model.State → C → Prop} {start : real.State} {init : model.State}
    (first : same start init)
    (hidden : ∀ p q s c, same p s → same q s → Agree model real same p s c → Agree model real same q s c)
    (test : ∀ s cs, Run model world init cs s → ∀ c, world s c → ∃ q, same q s ∧ Agree model real same q s c)
    {cs : List C} {s : model.State} (run : Run model world init cs s) :
    real.answers start cs = model.answers init cs ∧ same (real.after start cs) s := by
  suffices ∀ cs (q : real.State) (u : model.State) (before : List C), same q u → Run model world init before u →
      ∀ s, Run model world u cs s → real.answers q cs = model.answers u cs ∧ same (real.after q cs) s from this cs start init [] first .nil s run
  intro cs
  induction cs with
  | nil => intro q u _ hq _ s h; cases h; exact ⟨rfl, hq⟩
  | cons c cs ih =>
    intro q u before hq hb s h
    cases h with
    | cons hc h =>
      obtain ⟨p, hp, ha⟩ := test _ _ hb c hc
      obtain ⟨h1, h2⟩ := hidden p q u c hp hq ha
      obtain ⟨a, b⟩ := ih _ _ _ h1 (hb.append hc) s h
      exact ⟨by simp only [Machine.answers, h2, a], b⟩

end Goint.Model
