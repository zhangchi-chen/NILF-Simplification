import MathGenome.RationalMapsRigidity
import Lean

open Lean Elab Command

/- Walk kernel terms directly, without using the exported axiom table. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let k := env.checked.get
  for root in [`YeChenII.main_rigidity, `YeChenII.hyperbolic_open_and_dense] do
    let mut seen : NameSet := {}
    let mut axs : NameSet := {}
    let mut todo : List Name := [root]
    let mut project : Nat := 0
    let mut theorems : Nat := 0
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := k.find? n | throwError m!"Missing {n}"
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!
        if (`MathGenome.Internal.RationalMapsRigidity).isPrefixOf m then
          project := project + 1
          if ci.isTheorem then theorems := theorems + 1
      let push (e : Expr) (deferred : List Name) := e.getUsedConstants.toList ++ deferred
      todo := push ci.type todo
      match ci with
      | .axiomInfo a => axs := axs.insert a.name
      | .defnInfo d => todo := push d.value todo
      | .thmInfo t => todo := push t.value todo
      | .opaqueInfo o => todo := push o.value todo
      | .inductInfo d => todo := d.ctors ++ todo
      | _ => pure ()
    logInfo m!"{root}, reachable constants {seen.toList.length}, project {project} (theorems {theorems}), axioms {axs.toList}"
    for ax in axs.toList do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do
        logError m!"Unexpected axiom {ax}"
    for n in [`YeChenII.cl_forward, `YeChenII.flexiblePresentation_juliaFields,
        `YeChenII.regularJuliaField, `YeChenII.hi_active_return, `YeChenII.hi_active_scales,
        `YeChenII.criticalFlightTransfer, `YeChenII.parameterReduction, `YeChenII.four,
        `YeChenII.hyperbolic_open_and_expanding, `YeChenII.termNoidentity] do
      logInfo m!"{root} reaches {n} = {seen.contains n}"

