import MathGenome.ExponentialMapsRigidity
import MathGenome.RationalMapsRigidity
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let k := env.checked.get
  let one := [`YeChenExp.no_invariant_line_fields, `YeChenExp.isOpen_dense_hyperbolic]
  let two := [`YeChenII.main_rigidity, `YeChenII.hyperbolic_open_and_dense]
  let roots := one ++ two
  let samples := [`YeChenII.latNearest, `YeChenII.criticalTargets, `YeChenExp.exists_small_effective_germ]
  let tests := (roots ++ samples).map (fun x => (x,[x])) ++ [(`PartI,one),(`PartII,two),(`Combined,roots)]
  for (test, start) in tests do
    let mut seen : NameSet := {}
    let mut axs : NameSet := {}
    let mut todo : List Name := start
    let mut project : Nat := 0
    let mut thms : Nat := 0
    let mut localLib : Nat := 0
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := k.find? n | throwError m!"Missing {n}"
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!
        if (`MathGenome).isPrefixOf m then localLib := localLib + 1
        if (`MathGenome.Internal.RationalMapsRigidity).isPrefixOf m ||
            (`MathGenome.Internal.ExponentialMapsRigidity).isPrefixOf m then
          project := project + 1
          if ci.isTheorem then thms := thms + 1
      todo := ci.type.getUsedConstants.toList ++ todo
      match ci with
      | .axiomInfo a => axs := axs.insert a.name
      | .defnInfo d => todo := d.value.getUsedConstants.toList ++ todo
      | .thmInfo t => todo := t.value.getUsedConstants.toList ++ todo
      | .opaqueInfo o => todo := o.value.getUsedConstants.toList ++ todo
      | .inductInfo d => todo := d.ctors ++ todo
      | _ => pure ()
    for ax in axs.toList do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax}"
    logInfo s!"ROOT {test} {seen.toList.length} {localLib} {project} {thms} {seen.contains `YeChenII.rtRotation} {seen.contains `YeChenII.rtPrefixIsometries}"
