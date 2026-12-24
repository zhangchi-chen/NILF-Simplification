import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaPlane
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusStep
import MathGenome.ExponentialMapsRigidity
import MathGenome.Internal.ExponentialMapsRigidity.Formalized
import Lean

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let k := env.checked.get
  let names ← IO.FS.lines "bindings.txt"
  unless names.size == 1775 do throwError "Expected 1775 declared names"
  for root in [`YeChenExp.no_invariant_line_fields, `YeChenExp.no_invariant_geometric_line_fields, `YeChenExp.isOpen_dense_hyperbolic, `YeChenExp.stability_components_hyperbolic, `YeChenExp.no_standing] do
    let mut seen : NameSet := {}
    let mut todo : List Name := [root]
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := k.find? n | throwError m!"Unresolved {n}"
      let push (e : Expr) (deferred : List Name) := e.getUsedConstants.toList ++ deferred
      todo := push ci.type todo
      match ci with
      | .axiomInfo ax =>
        unless [`propext,`Classical.choice,`Quot.sound].contains ax.name do throwError m!"Axiom {ax.name}"
      | .defnInfo d => todo := push d.value todo
      | .thmInfo t => todo := push t.value todo
      | .opaqueInfo o => todo := push o.value todo
      | .inductInfo d => todo := d.ctors ++ todo
      | _ => pure ()
    logInfo m!"root {root} {seen.toList.length}"
    for x in [`YeChenExp.no_standing, `YeChenExp.no_invariant_line_fields, `YeChenExp.isOpen_dense_hyperbolic, `YeChenExp.competitionAreaBound, `YeChenExp.successiveMinimaLogRatio, `YeChenExp.disjoint_relative_inverse_branches] do
      logInfo m!"route {root} {x} {seen.contains x}"
    for s in names do
      unless (k.find? s.toName).isSome do throwError m!"Unknown {s}"
      if seen.contains s.toName then logInfo m!"reachable {root} {s}"

