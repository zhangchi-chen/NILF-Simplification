import Lean
import MathGenome.ExponentialMapsRigidity
import MathGenome.Internal.ExponentialMapsRigidity.Formalized
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaPlane
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusStep

open Lean Elab Command Meta
set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- Perform a second comparison using closed expressions and the kernel,
-- including specifications that expose a telescope before the result sort.
run_cmd do
  let env ← getEnv
  let mut types : Nat := 0
  let mut vals : Nat := 0
  let mut bad : Nat := 0
  let mut seen : NameSet := {}
  for line in (← IO.FS.lines "requested-pairs.tsv") do
    let [s,i,v] := line.trimAscii.toString.splitOn "\t" | throwError "bad input"
    let spec ← getConstInfo s.toName
    let impl ← getConstInfo i.toName
    if seen.contains impl.name then throwError m!"duplicate {i}"
    seen := seen.insert impl.name
    let ls := impl.levelParams.map Level.param
    unless spec.levelParams.length == ls.length do throwError m!"levels {i}"
    let st := spec.type.instantiateLevelParams spec.levelParams ls
    let wanted ← liftTermElabM <| forallTelescope st fun xs _ =>
      mkForallFVars xs (mkAppN (mkConst spec.name ls) xs)
    if Kernel.isDefEqGuarded env {} impl.type wanted then types := types + 1
    else
      logError m!"type {i}"
      bad := bad + 1
    if v != "-" then
      let val ← getConstInfo v.toName
      unless val.levelParams.length == ls.length do throwError m!"value levels {i}"
      if Kernel.isDefEqGuarded env {} (mkConst impl.name ls) (mkConst val.name ls) then
        vals := vals + 1
      else
        logError m!"value {i}"
        bad := bad + 1
    else
      unless impl.isTheorem do throwError m!"not theorem {i}"
  logInfo m!"Kernel checked {types} types and {vals} values, mismatches {bad}"
  unless types == 1775 && vals == 533 && bad == 0 do throwError "binding check failed"

run_cmd do
  let env ← getEnv
  let nf ← getConstInfo "YeChenExp.no_invariant_line_fields".toName
  let ng ← getConstInfo "YeChenExp.no_invariant_geometric_line_fields".toName
  let od ← getConstInfo "YeChenExp.isOpen_dense_hyperbolic".toName
  let ty ← getConstInfo "Specs.YeChenExp.OpenDenseHyperbolic.isOpen_dense_hyperbolic_type".toName
  let some body := ty.value? | throwError "missing target definition"
  unless Kernel.isDefEqGuarded env {} od.type body do throwError "original rejected"
  unless body.isAppOfArity "And".toName 2 do throwError "expected conjunction"
  for (a,b,msg) in [(nf.type,ng.type,"coefficient/geometric swap"),
                    (nf.type,od.type,"swap main targets"),
                    (od.type,body.appArg!,"drop openness"),
                    (od.type,body.appFn!.appArg!,"drop density")] do
    if Kernel.isDefEqGuarded env {} a b then throwError m!"accepted {msg}"
    logInfo m!"Rejected {msg}"

#print YeChenExp.no_invariant_line_fields
#print YeChenExp.no_invariant_geometric_line_fields
#print YeChenExp.isOpen_dense_hyperbolic
#print YeChenExp.stability_components_hyperbolic
#print YeChenExp.no_standing
#print YeChenExp.dense_hyperbolic
#print YeChenExp.disjoint_relative_inverse_branches
#print Specs.YeChenExp.M134.disjoint_relative_inverse_branches_type
#print axioms YeChenExp.no_standing
#print axioms YeChenExp.disjoint_relative_inverse_branches
#print axioms YeChenExp.hyperbolic_iff_omittedValue_attracted
#print axioms YeChenExp.invariant_line_field_iff
#print axioms YeChenExp.additiveHyperbolic_iff
#print axioms YeChenExp.no_invariant_line_fields_iff_dense_hyperbolic

