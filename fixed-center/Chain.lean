import MathGenome.Internal.ExponentialMapsRigidity.FixedCenter.FixedRecords
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaPlane
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusStep
import MathGenome.ExponentialMapsRigidity
import MathGenome.Internal.ExponentialMapsRigidity.Formalized
import MathGenome.RationalMapsRigidity
import MathGenome.Internal.RationalMapsRigidity.Formalized
import Lean
open Lean Elab Command

-- Direct edges only. Count nodes, including both the root and leaf theorem.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let k := env.checked.get
  let mut thms : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`MathGenome.Internal.RationalMapsRigidity).isPrefixOf m ||
        (`MathGenome.Internal.ExponentialMapsRigidity).isPrefixOf m then
      for ci in env.header.moduleData[i]!.constants do
        if ci.isTheorem then thms := thms.insert ci.name
  let h ← IO.FS.Handle.mk "theorem-edges.tsv" .write
  for n in thms.toList do
    let some (.thmInfo t) := k.find? n | throwError m!"Missing theorem {n}"
    let deps := (t.type.getUsedConstants ++ t.value.getUsedConstants).filter thms.contains
    h.putStrLn (String.intercalate "\t" (n.toString :: deps.toList.map toString))
  h.flush
