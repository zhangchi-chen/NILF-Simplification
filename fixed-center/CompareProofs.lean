import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.FixedRecords
import MathGenome.ExponentialMapsRigidity
import MathGenome.RationalMapsRigidity
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let k := env.checked.get
  let some before := k.find? `YeChenExp.no_invariant_line_fields | throwError "Missing original"
  let some after := k.find? `YeChenExp.FixedFinish.fixed_center_nilf | throwError "Missing alternative"
  unless before.isTheorem && after.isTheorem && before.type == after.type do
    throwError "Public type mismatch"
  logInfo "PASS identical statement"
  let tests := [(`Original,[`YeChenExp.no_invariant_line_fields]),
                (`Alternative,[`YeChenExp.FixedFinish.fixed_center_nilf])]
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
          if ci.isTheorem then
            thms := thms + 1
            IO.println s!"REACH {test} {m} {n}"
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
    if test == `Alternative then
      for n in [`YeChenExp.no_invariant_line_fields, `YeChenExp.no_standing,
          `YeChenExp.no_standing_conditional, `YeChenExp.competitionAreaBound,
          `YeChenExp.competitionSelectedStretch, `YeChenExp.competitionRecoversLabels,
          `YeChenExp.competitionCover, `YeChenExp.chooseRecordRow] do
        if seen.contains n then throwError m!"Unexpected old dependency {n}"
      for n in [`YeChenExp.ShortProof.uniform_short, `YeChenExp.FixedFinish.freeze,
          `SinglePeriod.univalent_gain, `YeChenExp.FixedFinish.finite_area] do
        unless seen.contains n do throwError m!"Missing new dependency {n}"
    logInfo s!"ROOT {test} {seen.toList.length} {localLib} {project} {thms}"
