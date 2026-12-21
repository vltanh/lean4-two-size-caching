module

public meta import Lean.Elab.Command
import all TwoSizeCaching
import all TwoSizeCaching.Accounting
import all TwoSizeCaching.Aggregation
import all TwoSizeCaching.Approximation
import all TwoSizeCaching.Arithmetic
import all TwoSizeCaching.Blocks
import all TwoSizeCaching.Chain
import all TwoSizeCaching.Circuit
import all TwoSizeCaching.Clauses
import all TwoSizeCaching.Comparison
import all TwoSizeCaching.Compression
import all TwoSizeCaching.Counts
import all TwoSizeCaching.Cuts
import all TwoSizeCaching.Defs
import all TwoSizeCaching.Encoding
import all TwoSizeCaching.GapSteps
import all TwoSizeCaching.Group
import all TwoSizeCaching.Guards
import all TwoSizeCaching.Integrality
import all TwoSizeCaching.Lights
import all TwoSizeCaching.Lock
import all TwoSizeCaching.Network
import all TwoSizeCaching.Path
import all TwoSizeCaching.Prefix
import all TwoSizeCaching.Reduction
import all TwoSizeCaching.Steps
import all TwoSizeCaching.Transitions
import all TwoSizeCaching.Width
import all Palomar.Solution

/-! # Axiom audit of the library and the compared proofs

Import all declarations so the traversal can inspect private helper proofs.
The Challenge shares names with the library and is checked separately by Comparator.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := false
  let mut results : Array String := #[]
  for name in env.header.moduleNames, md in env.header.moduleData do
    if (`TwoSizeCaching).isPrefixOf name || name == `Palomar.Solution then
      for decl in md.constNames do
        let axioms ← liftCoreM (collectAxioms decl)
        let extra := axioms.filter fun a => !allowed.contains a
        unless extra.isEmpty do
          throwError m!"{decl} uses unapproved axioms {extra}"
        if name == `Palomar.Solution && (`Caching).isPrefixOf decl then
          checked := true
          results := results.push (toString decl)
          logInfo m!"{decl} uses {axioms}"
  unless checked do throwError "No compared proofs found"
  IO.FS.writeFile ".lake/compared.txt" ("\n".intercalate results.toList ++ "\n")
