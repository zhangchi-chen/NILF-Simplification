import MathGenome.RationalMapsRigidity
import MathGenome.Internal.RationalMapsRigidity.Formalized
import Lean

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let k := env.checked.get
  let names ← IO.FS.lines "bindings.txt"
  unless names.size == 2220 do throwError "Expected 2220 declared names"
  for root in [`YeChenII.main_rigidity, `YeChenII.hyperbolic_open_and_dense] do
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
    for s in names do
      unless (k.find? s.toName).isSome do throwError m!"Unknown {s}"
      if seen.contains s.toName then logInfo m!"reachable {root} {s}"

-- A type checker must reject the wrong destination, and two deliberately
-- changed propositions obtained by removing the first conjunct.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let a ← getConstInfo `YeChenII.main_rigidity
  let b ← getConstInfo `YeChenII.hyperbolic_open_and_dense
  if Kernel.isDefEqGuarded env {} a.type b.type then throwError "Swapped theorem types accepted"
  logInfo "Rejected swapped theorem types"
  for (ci, ty) in [(a, `YeChenII.MainRigiditySpec.main_rigidity_type),
                    (b, `YeChenII.EnMainSpec.hyperbolic_open_and_dense_type)] do
    let spec ← getConstInfo ty
    let some body := spec.value? | throwError "No spec body"
    unless Kernel.isDefEqGuarded env {} ci.type body do throwError m!"Control failed {ty}"
    let rec dropFirst (e : Expr) : Option Expr := do
      if let .forallE n t b bi := e then
        return .forallE n t (← dropFirst b) bi
      if e.isAppOfArity `And 2 then return e.appArg!
      none
    let some altered := dropFirst body | throwError "Conjunction not found"
    if Kernel.isDefEqGuarded env {} ci.type altered then throwError "Dropped clause accepted"
    logInfo m!"Checked original and rejected missing first conjunct {ty}"

#check YeChenII.hasInvariantJuliaLineField_iff_flexibleLattes
#check YeChenII.hyperbolic_open_and_expanding
#check YeChenII.hyperbolic_classes_dense
#check YeChenII.exists_flexible_degree_four
#check YeChenII.flexible_doubling_branch_dynamics
#check YeChenII.flexible_doubling_winding
#print axioms YeChenII.hasInvariantJuliaLineField_iff_flexibleLattes
#print axioms YeChenII.hyperbolic_open_and_expanding
#print axioms YeChenII.hyperbolic_classes_dense
#print axioms YeChenII.exists_flexible_degree_four
#print axioms YeChenII.flexible_doubling_branch_dynamics
#print axioms YeChenII.flexible_doubling_winding
