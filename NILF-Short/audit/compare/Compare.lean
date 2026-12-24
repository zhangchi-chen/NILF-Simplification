import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaPlane
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusStep
import MathGenome.ExponentialMapsRigidity
import MathGenome.Internal.ExponentialMapsRigidity.Formalized
import MathGenome.RationalMapsRigidity
import MathGenome.Internal.RationalMapsRigidity.Formalized
-- Only for comparing the old abbreviated right-hand side in ThinSolveSpec.constant.
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusBasis
import Lean
open Lean Elab Command

/- Read the frozen kernel entries without importing their modules into this environment.
Compare the registered interfaces and every non-private type or definition in the two
specification namespaces. Theorems may have new proofs. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut targets : NameSet := {}
  let mut hits : NameSet := {}
  let mut types : Nat := 0
  let mut vals : Nat := 0
  let mut specCount : Nat := 0
  let mut specVals : Nat := 0
  for line in (← IO.FS.lines "registered.txt") do
    targets := targets.insert line.toName
  unless targets.toList.length == 3995 do throwError "registered names"
  for line in (← IO.FS.lines "original.tsv") do
    let [m, f] := line.splitOn "\t" | throwError "bad baseline record"
    let parts ← readModuleDataParts #[System.FilePath.mk f]
    let some (md, _) := parts.back? | throwError "missing frozen module"
    let spec := m.contains ".Specs."
    for ci in md.constants do
      let n := ci.name
      let check := targets.contains n
      if !check && !(spec && !n.isInternal && !isPrivateName n && !ci.isUnsafe && !ci.isPartial) then
        continue
      if hits.contains n then continue
      hits := hits.insert n
      let .some now := env.find? n | throwError m!"Removed {n}"
      unless ci.isTheorem == now.isTheorem && ci.levelParams.length == now.levelParams.length do
        throwError m!"Kind or universe mismatch {n}"
      let ls := now.levelParams.map Level.param
      let sub (e : Expr) := e.instantiateLevelParams ci.levelParams ls
      unless Kernel.isDefEqGuarded env {} (sub ci.type) now.type do throwError m!"Changed type {n}"
      if check then types := types + 1 else specCount := specCount + 1
      if !ci.isTheorem then
        if let some old := ci.value? (allowOpaque := true) then
          let some new := now.value? (allowOpaque := true) | throwError m!"No value {n}"
          unless Kernel.isDefEqGuarded env {} (sub old) new do throwError m!"Changed value {n}"
          if check then vals := vals + 1 else specVals := specVals + 1
  unless types == 3995 do throwError m!"Only {types} registered declarations compared"
  logInfo m!"PASS original and candidate: {types} registered types, {vals} values, {specCount} additional specification types, {specVals} specification values."

