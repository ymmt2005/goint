import Lean
import Goint.Checker
import Goint.Search
import Goint.Turns
import Goint.Conditions
import Goint.Covers
import Goint.Model.Examples

/-!
The theorems of docs/temporal.md and docs/go-models.md. README.md has a list.
-/

/- A proof can only be as good as what it assumes. The build fails if a theorem uses another axiom than those that nearly all proofs in Lean use. A gap (`sorry`) is one, too. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  -- The environment has only imported files.
  for file in ← System.FilePath.walkDir "Goint" do
    if file.extension == some "lean" then
      unless modules.contains ((file.withExtension "").components.foldl .str .anonymous) do
        logError m!"{file} needs an import, or else nobody looks at its axioms"
  for (name, info) in env.constants.toList do
    if (env.getModuleIdxFor? name).any fun i => (`Goint).isPrefixOf modules[i]! then
      if info.isAxiom then logError m!"{name} is an axiom"
      if info.isTheorem then
        for a in ← liftCoreM (collectAxioms name) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do logError m!"{name} uses {a}"
