import Goint.Conditions
import Goint.Covers

/-!
The checker as a program, for the test that compares it with the checker of goint. Each line of the input is a case: a graph, a property and the steps of a proof. The answer is one line, too. It begins with the property after goint has merged its conditions. The steps are for the property as it is. For each step, it says what is left to show, or that the step is wrong. Then nothing changes.

The line "covers" asks for all values of `Way.covers` instead.

internal/temporal/lean_test.go and TestLeanCovers in internal/temporal/search write the input, and read the answer. Nothing is proved about this file, but the last word comes from `accepts`, to which Theorem 4 applies.
-/

open Goint

/-! ## Input: words with a space between them. The length of each list comes first. -/

abbrev Read := StateT (List String) Option

def word : Read String := do
  let w :: rest ← get | failure
  set rest
  return w

def number : Read Nat := do (← word).toNat?

def listOf (one : Read α) : Read (List α) := do (List.range (← number)).mapM fun _ => one

partial def formula : Read Formula := do
  match ← word with
  | "c" => return .cond (← number)
  | "not" => return .not (← formula)
  | "and" => return .and (← listOf formula)
  | "or" => return .or (← listOf formula)
  | "always" => return .always (← formula)
  | "eventually" => return .eventually (← formula)
  | _ => failure

def graph : Read Finite := do
  let initial ← listOf number
  let stay ← listOf number
  let next ← listOf (listOf do return (← number, ← number))
  let conds ← listOf (listOf number)
  return ⟨initial, stay.toArray, next.toArray, conds.toArray⟩

/-- A step, or none if goint can write something that is no step here. -/
def step : Read (Option ProofStep) := do
  match ← word with
  | "bad" => return none
  | "never" => return some .never
  | "either" => return some (.either (← formula))
  | "steady" => return some (.steady (← formula))
  | "settle" => return some .settle
  | "paths" => return some (.paths ⟨← listOf formula, ← listOf formula⟩ (← listOf formula) (← listOf number).toArray)
  | "avoid" => return some (.avoid (← listOf number) (← listOf number).toArray)
  | "choose" => return some (.choose (← formula))
  | _ => failure

/-! ## Output -/

partial def text : Formula → String
  | .cond c => s!"c{c}"
  | .not a => s!"not({text a})"
  | .and as => s!"and({", ".intercalate (as.map text)})"
  | .or as => s!"or({", ".intercalate (as.map text)})"
  | .always a => s!"always({text a})"
  | .eventually a => s!"eventually({text a})"

def wants (p : Problem) : String := " ".intercalate (p.map fun x => s!"{text x.1}={x.2}")

def withNotes (s : String) (notes : List Problem) : String := " | ".intercalate (s :: notes.map wants)

def goal : Goal → String
  | .problem p notes => withNotes s!"problem {wants p}" notes
  | .inside i =>
    let places := fun (has : Mark → Bool) => i.marks.zipIdx.filterMap fun (m, n) => if has m then some n else none
    let demands := i.condition.filterMap fun | .mark m v => (i.marks.idxOf? m).map (·, v) | _ => none
    let marks := fun v => ((demands.filter (·.2 = v)).map (·.1)).eraseDups.mergeSort
    let others := i.wants.filter fun x => (demand x.1 x.2) matches .or _
    let steps := (i.edges.map fun e => (e.src, e.dst, places fun m => m ∈ e.marks)).mergeSort fun a b => a.1 < b.1 || a.1 = b.1 && a.2.1 ≤ b.2.1
    withNotes s!"inside {i.nodes} steps {" ".intercalate (steps.eraseReps.map fun (v, w, marks) => s!"{v}>{w}{marks}")} yes {marks true} no {marks false} or {wants others}" i.notes

/-- What to say about each step, and the steps that are right. After a step that leaves nothing, the next goal is there once more. -/
def run (g : Finite) (asked : List Formula) : List Goal → List (Option ProofStep) → List String × List ProofStep
  | goal :: goals, some step :: steps => match check g asked goal step with
    | some left =>
      let (says, right) := run g asked (left ++ goals) steps
      (s!"left {"; ".intercalate ((if left.isEmpty then goals.take 1 else left).map _root_.goal)}" :: says, step :: right)
    | none => let (says, right) := run g asked (goal :: goals) steps; ("wrong" :: says, right)
  | goals, _ :: steps => let (says, right) := run g asked goals steps; ("wrong" :: says, right)
  | _, [] => ([], [])

/-- A digit for each two ways and what mattered. The last one changes first. -/
def covers : String :=
  let bools := [false, true]
  let ways : List Covers.Way := [.undecided, .settleLast, .casesFirst].flatMap fun o => bools.map (⟨o, ·⟩)
  let mattered : List Covers.Mattered := bools.flatMap fun o => bools.flatMap fun p => bools.map (⟨o, p, ·⟩)
  String.join (ways.flatMap fun w => mattered.flatMap fun m => ways.map fun other => if w.covers m other then "1" else "0")

def answer (line : String) : Option String := do
  if line = "covers" then return covers
  let ((g, property, steps), rest) ← (do return (← graph, ← formula, ← listOf step) : Read _).run (line.splitToList (· = ' '))
  guard rest.isEmpty
  let (says, right) := run g property.asked [firstGoal property] steps
  return " # ".intercalate (s!"property {text (g.merge property)}" :: says ++ [if accepts g property right then "accepted" else "not complete"])

def main : IO UInt32 := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some answer := answer line.trimAsciiEnd.toString | IO.eprintln s!"cannot read this: {line}"; return 1
    IO.println answer
  return 0
